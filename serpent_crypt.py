#!/usr/bin/env python3
"""
Serpent file encryption tool.

Encrypts and decrypts files using the Serpent block cipher in CBC mode.
Keys are derived from passwords via PBKDF2-SHA256.

Usage:
    python3 serpent_crypt.py encrypt <input> <output> [--password PASSWORD]
    python3 serpent_crypt.py decrypt <input> <output> [--password PASSWORD]
"""

import argparse
import hashlib
import hmac
import os
import struct
import sys
import getpass


# ---------------------------------------------------------------------------
# Serpent S-boxes and inverse S-boxes
# ---------------------------------------------------------------------------

SBOX = [
    [3, 8, 15, 1, 10, 6, 5, 11, 14, 13, 4, 2, 7, 0, 9, 12],
    [15, 12, 2, 7, 9, 0, 5, 10, 1, 11, 14, 8, 6, 13, 3, 4],
    [8, 6, 7, 9, 3, 12, 10, 15, 13, 1, 14, 4, 0, 11, 5, 2],
    [0, 15, 11, 8, 12, 9, 6, 3, 13, 1, 2, 4, 10, 7, 5, 14],
    [1, 15, 8, 3, 12, 0, 11, 6, 2, 5, 4, 10, 9, 14, 7, 13],
    [15, 5, 2, 11, 4, 10, 9, 12, 0, 3, 14, 8, 13, 6, 7, 1],
    [7, 2, 12, 5, 8, 4, 6, 11, 14, 9, 1, 15, 13, 3, 10, 0],
    [1, 13, 15, 0, 14, 8, 2, 11, 7, 4, 12, 10, 9, 3, 5, 6],
]

SBOX_INV = [
    [13, 3, 11, 0, 10, 6, 5, 12, 1, 14, 4, 7, 15, 9, 8, 2],
    [5, 8, 2, 14, 15, 6, 12, 3, 11, 4, 7, 9, 1, 13, 10, 0],
    [12, 9, 15, 4, 11, 14, 1, 2, 0, 3, 6, 13, 5, 8, 10, 7],
    [0, 9, 10, 7, 11, 14, 6, 13, 3, 5, 12, 2, 4, 8, 15, 1],
    [5, 0, 8, 3, 10, 9, 7, 14, 2, 12, 11, 6, 4, 15, 13, 1],
    [8, 15, 2, 9, 4, 1, 13, 14, 11, 6, 5, 3, 7, 12, 10, 0],
    [15, 10, 1, 13, 5, 3, 6, 0, 4, 9, 14, 7, 2, 12, 8, 11],
    [3, 0, 6, 13, 9, 14, 15, 8, 5, 12, 11, 7, 10, 1, 4, 2],
]


# ---------------------------------------------------------------------------
# Serpent core
# ---------------------------------------------------------------------------

BLOCK_SIZE = 16  # 128-bit blocks
PHI = 0x9e3779b9  # Golden ratio fractional part


def _rotate_left(val: int, n: int, bits: int = 32) -> int:
    mask = (1 << bits) - 1
    return ((val << n) | (val >> (bits - n))) & mask


def _key_schedule(key: bytes) -> list[list[int]]:
    """Derive 33 round keys (each 128 bits = 4 x 32-bit words)."""
    # Pad key to 256 bits
    key_len = len(key)
    if key_len < 32:
        key = key + b"\x01" + b"\x00" * (31 - key_len)
    key = key[:32]

    # Load key as 8 x 32-bit little-endian words
    w = list(struct.unpack_from("<8I", key))

    # Expand to 132 prekey words using the recurrence
    for i in range(8, 140):
        val = w[i - 8] ^ w[i - 5] ^ w[i - 3] ^ w[i - 1] ^ PHI ^ (i - 8)
        w.append(_rotate_left(val, 11))

    prekey = w[8:]  # 132 words

    # Apply S-boxes to produce 33 round keys
    round_keys = []
    for r in range(33):
        sbox_idx = (3 - r) % 8
        k = []
        for word_idx in range(4):
            val = 0
            for bit in range(32):
                nibble = (
                    ((prekey[r * 4] >> bit) & 1)
                    | (((prekey[r * 4 + 1] >> bit) & 1) << 1)
                    | (((prekey[r * 4 + 2] >> bit) & 1) << 2)
                    | (((prekey[r * 4 + 3] >> bit) & 1) << 3)
                )
                out_nibble = SBOX[sbox_idx][nibble]
                if word_idx == 0:
                    val |= (out_nibble & 1) << bit
                elif word_idx == 1:
                    val |= ((out_nibble >> 1) & 1) << bit
                elif word_idx == 2:
                    val |= ((out_nibble >> 2) & 1) << bit
                else:
                    val |= ((out_nibble >> 3) & 1) << bit
            k.append(val)
        round_keys.append(k)

    return round_keys


def _linear_transform(x0: int, x1: int, x2: int, x3: int):
    x0 = _rotate_left(x0, 13)
    x2 = _rotate_left(x2, 3)
    x1 ^= x0 ^ x2
    x3 ^= x2 ^ ((x0 << 3) & 0xFFFFFFFF)
    x1 = _rotate_left(x1, 1)
    x3 = _rotate_left(x3, 7)
    x0 ^= x1 ^ x3
    x2 ^= x3 ^ ((x1 << 7) & 0xFFFFFFFF)
    x0 = _rotate_left(x0, 5)
    x2 = _rotate_left(x2, 22)
    return x0, x1, x2, x3


def _linear_transform_inv(x0: int, x1: int, x2: int, x3: int):
    x2 = _rotate_left(x2, 10)
    x0 = _rotate_left(x0, 27)
    x2 ^= x3 ^ ((x1 << 7) & 0xFFFFFFFF)
    x0 ^= x1 ^ x3
    x3 = _rotate_left(x3, 25)
    x1 = _rotate_left(x1, 31)
    x3 ^= x2 ^ ((x0 << 3) & 0xFFFFFFFF)
    x1 ^= x0 ^ x2
    x2 = _rotate_left(x2, 29)
    x0 = _rotate_left(x0, 19)
    return x0, x1, x2, x3


def _apply_sbox(sbox_idx: int, x0: int, x1: int, x2: int, x3: int):
    sb = SBOX[sbox_idx]
    y0 = y1 = y2 = y3 = 0
    for bit in range(32):
        nibble = (
            ((x0 >> bit) & 1)
            | (((x1 >> bit) & 1) << 1)
            | (((x2 >> bit) & 1) << 2)
            | (((x3 >> bit) & 1) << 3)
        )
        out = sb[nibble]
        y0 |= (out & 1) << bit
        y1 |= ((out >> 1) & 1) << bit
        y2 |= ((out >> 2) & 1) << bit
        y3 |= ((out >> 3) & 1) << bit
    return y0, y1, y2, y3


def _apply_sbox_inv(sbox_idx: int, x0: int, x1: int, x2: int, x3: int):
    sb = SBOX_INV[sbox_idx]
    y0 = y1 = y2 = y3 = 0
    for bit in range(32):
        nibble = (
            ((x0 >> bit) & 1)
            | (((x1 >> bit) & 1) << 1)
            | (((x2 >> bit) & 1) << 2)
            | (((x3 >> bit) & 1) << 3)
        )
        out = sb[nibble]
        y0 |= (out & 1) << bit
        y1 |= ((out >> 1) & 1) << bit
        y2 |= ((out >> 2) & 1) << bit
        y3 |= ((out >> 3) & 1) << bit
    return y0, y1, y2, y3


def serpent_encrypt_block(plaintext: bytes, round_keys: list[list[int]]) -> bytes:
    """Encrypt a single 16-byte block."""
    assert len(plaintext) == 16
    b0, b1, b2, b3 = struct.unpack_from("<4I", plaintext)

    for r in range(32):
        # XOR with round key
        b0 ^= round_keys[r][0]
        b1 ^= round_keys[r][1]
        b2 ^= round_keys[r][2]
        b3 ^= round_keys[r][3]

        # S-box
        b0, b1, b2, b3 = _apply_sbox(r % 8, b0, b1, b2, b3)

        # Linear transform (skip on last round)
        if r < 31:
            b0, b1, b2, b3 = _linear_transform(b0, b1, b2, b3)

    # Final key mixing
    b0 ^= round_keys[32][0]
    b1 ^= round_keys[32][1]
    b2 ^= round_keys[32][2]
    b3 ^= round_keys[32][3]

    return struct.pack("<4I", b0, b1, b2, b3)


def serpent_decrypt_block(ciphertext: bytes, round_keys: list[list[int]]) -> bytes:
    """Decrypt a single 16-byte block."""
    assert len(ciphertext) == 16
    b0, b1, b2, b3 = struct.unpack_from("<4I", ciphertext)

    # Undo final key mixing
    b0 ^= round_keys[32][0]
    b1 ^= round_keys[32][1]
    b2 ^= round_keys[32][2]
    b3 ^= round_keys[32][3]

    for r in range(31, -1, -1):
        # Inverse S-box
        b0, b1, b2, b3 = _apply_sbox_inv(r % 8, b0, b1, b2, b3)

        # XOR with round key
        b0 ^= round_keys[r][0]
        b1 ^= round_keys[r][1]
        b2 ^= round_keys[r][2]
        b3 ^= round_keys[r][3]

        # Inverse linear transform (skip on last round, i.e. r==0)
        if r > 0:
            b0, b1, b2, b3 = _linear_transform_inv(b0, b1, b2, b3)

    return struct.pack("<4I", b0, b1, b2, b3)


# ---------------------------------------------------------------------------
# CBC mode helpers
# ---------------------------------------------------------------------------

def _xor_blocks(a: bytes, b: bytes) -> bytes:
    return bytes(x ^ y for x, y in zip(a, b))


def _pkcs7_pad(data: bytes, block_size: int = 16) -> bytes:
    pad_len = block_size - (len(data) % block_size)
    return data + bytes([pad_len] * pad_len)


def _pkcs7_unpad(data: bytes) -> bytes:
    if not data:
        raise ValueError("Empty data")
    pad_len = data[-1]
    if pad_len == 0 or pad_len > 16:
        raise ValueError("Invalid PKCS7 padding")
    if data[-pad_len:] != bytes([pad_len] * pad_len):
        raise ValueError("Invalid PKCS7 padding bytes")
    return data[:-pad_len]


def cbc_encrypt(plaintext: bytes, round_keys: list[list[int]], iv: bytes) -> bytes:
    plaintext = _pkcs7_pad(plaintext)
    ciphertext = b""
    prev = iv
    for i in range(0, len(plaintext), BLOCK_SIZE):
        block = plaintext[i : i + BLOCK_SIZE]
        block = _xor_blocks(block, prev)
        encrypted = serpent_encrypt_block(block, round_keys)
        ciphertext += encrypted
        prev = encrypted
    return ciphertext


def cbc_decrypt(ciphertext: bytes, round_keys: list[list[int]], iv: bytes) -> bytes:
    if len(ciphertext) % BLOCK_SIZE != 0:
        raise ValueError("Ciphertext length is not a multiple of block size")
    plaintext = b""
    prev = iv
    for i in range(0, len(ciphertext), BLOCK_SIZE):
        block = ciphertext[i : i + BLOCK_SIZE]
        decrypted = serpent_decrypt_block(block, round_keys)
        plaintext += _xor_blocks(decrypted, prev)
        prev = block
    return _pkcs7_unpad(plaintext)


# ---------------------------------------------------------------------------
# Key derivation
# ---------------------------------------------------------------------------

MAGIC = b"SERPENT1"   # file header magic
ITERATIONS = 200_000


def _derive_key(password: str, salt: bytes) -> bytes:
    """Derive a 256-bit key from a password using PBKDF2-SHA256."""
    return hashlib.pbkdf2_hmac("sha256", password.encode(), salt, ITERATIONS, dklen=32)


# ---------------------------------------------------------------------------
# HMAC-based authentication tag
# ---------------------------------------------------------------------------

def _compute_mac(auth_key: bytes, iv: bytes, ciphertext: bytes) -> bytes:
    return hmac.new(auth_key, iv + ciphertext, hashlib.sha256).digest()


# ---------------------------------------------------------------------------
# File format
# ---------------------------------------------------------------------------
# MAGIC (8 bytes) | SALT (32 bytes) | IV (16 bytes) | MAC (32 bytes) | CIPHERTEXT

def encrypt_file(input_path: str, output_path: str, password: str) -> None:
    salt = os.urandom(32)
    iv = os.urandom(BLOCK_SIZE)

    key_material = _derive_key(password, salt)
    enc_key = key_material[:16]   # 128-bit encryption key
    auth_key = key_material[16:]  # 128-bit authentication key (expanded to 256 later)

    # Derive full 256-bit auth key
    auth_key = hashlib.sha256(auth_key + b"auth").digest()

    round_keys = _key_schedule(enc_key)

    with open(input_path, "rb") as f:
        plaintext = f.read()

    print(f"Encrypting {len(plaintext):,} bytes...")
    ciphertext = cbc_encrypt(plaintext, round_keys, iv)
    mac = _compute_mac(auth_key, iv, ciphertext)

    with open(output_path, "wb") as f:
        f.write(MAGIC)
        f.write(salt)
        f.write(iv)
        f.write(mac)
        f.write(ciphertext)

    print(f"Wrote {len(MAGIC) + 32 + 16 + 32 + len(ciphertext):,} bytes to {output_path!r}")


def decrypt_file(input_path: str, output_path: str, password: str) -> None:
    with open(input_path, "rb") as f:
        magic = f.read(8)
        if magic != MAGIC:
            raise ValueError("Not a valid Serpent-encrypted file")
        salt = f.read(32)
        iv = f.read(BLOCK_SIZE)
        stored_mac = f.read(32)
        ciphertext = f.read()

    key_material = _derive_key(password, salt)
    enc_key = key_material[:16]
    auth_key = hashlib.sha256(key_material[16:] + b"auth").digest()

    computed_mac = _compute_mac(auth_key, iv, ciphertext)
    if not hmac.compare_digest(stored_mac, computed_mac):
        raise ValueError("Authentication failed: wrong password or corrupted file")

    round_keys = _key_schedule(enc_key)

    print(f"Decrypting {len(ciphertext):,} bytes of ciphertext...")
    plaintext = cbc_decrypt(ciphertext, round_keys, iv)

    with open(output_path, "wb") as f:
        f.write(plaintext)

    print(f"Wrote {len(plaintext):,} bytes to {output_path!r}")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def main() -> None:
    parser = argparse.ArgumentParser(
        description="Encrypt/decrypt files with the Serpent cipher (CBC mode, PBKDF2 key derivation)"
    )
    parser.add_argument("action", choices=["encrypt", "decrypt"])
    parser.add_argument("input", help="Input file path")
    parser.add_argument("output", help="Output file path")
    parser.add_argument(
        "--password",
        help="Encryption password (prompted securely if omitted)",
    )
    args = parser.parse_args()

    if args.password:
        password = args.password
    else:
        password = getpass.getpass("Password: ")
        if args.action == "encrypt":
            confirm = getpass.getpass("Confirm password: ")
            if password != confirm:
                sys.exit("Passwords do not match.")

    if not os.path.isfile(args.input):
        sys.exit(f"Input file not found: {args.input!r}")

    try:
        if args.action == "encrypt":
            encrypt_file(args.input, args.output, password)
        else:
            decrypt_file(args.input, args.output, password)
    except ValueError as exc:
        sys.exit(f"Error: {exc}")


if __name__ == "__main__":
    main()
