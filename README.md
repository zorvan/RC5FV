# Formal Verification of Rust Implementation of RC5 blockcipher

## Key Components

### Algorithm Structure

- WordSize enumeration for supported word sizes (8, 16, 32, 64, 128 bits)
- RC5State structure containing cipher parameters and subkeys
- Magic constants derived from the golden ratio

### Core Operations

- Bitwise Operations: rotateLeft, rotateRight with word-size masking
- Modular Arithmetic: modAdd, modSub for wrapping operations
- Key Schedule: Byte-to-word conversion and subkey expansion

### Encryption/Decryption

- encrypt and decrypt operations following RC5 specification
- Round functions that apply the core transformation

### Formal Verification Theorems

- Invertibility: encryptDecryptInverse and decryptEncryptInverse proving bidirectional equivalence

- Security: keyDifference property ensuring different keys produce different outputs

- Bitwise Properties: Rotation composability, bit-count preservation, XOR self-inverse

- Algebraic Properties: Modular addition associativity, commutativity, and identity laws

### Test Vectors

- Formal specifications for all 4 standard test configurations (8/12/4, 16/16/8, 32/20/16, 64/24/24)
- Coverage for non-standard word sizes

### Correctness Lemmas

- Subkey table size validation
- Word masking safety bounds
- Algebraic properties of rotation and XOR operations
- Group-theoretic structure of modular addition
