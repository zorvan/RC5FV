# Remaining Formal Proof Tasks for RC5

This document outlines all remaining `sorry` proofs that need to be completed for full formal verification of the RC5 implementation.

## Summary Statistics

- **Total remaining proofs**: 27
- **High-priority cryptographic proofs**: 3
- **Key schedule correctness proofs**: 5
- **Utility/helper proofs**: 19

---

## 🔴 High-Priority Cryptographic Proofs

These are the core correctness properties that establish the cipher works correctly.

### 1. Encryption/Decryption Invertibility (`Tests/RustRC5.lean`)

**Location**: Lines 361-372

- **`encryptDecryptInverse`**: Encryption followed by decryption recovers plaintext
  - **Status**: `sorry`
  - **Complexity**: High - requires proving round-by-round invertibility
  - **Key challenge**: Proving that decryption rounds exactly invert encryption rounds
  - **Dependencies**: Rotation inverse proofs, XOR properties, modular arithmetic properties

- **`decryptEncryptInverse`**: Decryption followed by encryption recovers ciphertext
  - **Status**: `sorry`
  - **Complexity**: High - symmetric to encryptDecryptInverse
  - **Key challenge**: Same as above

- **`decryptionRecovery`**: General decryption recovery with key schedule
  - **Status**: `sorry`
  - **Complexity**: High - combines key schedule and encryption/decryption
  - **Key challenge**: Proving correctness through full key schedule setup

### 2. Key Difference Property (`Tests/RustRC5.lean`)

**Location**: Line 375-380

- **`keyDifference`**: Different keys produce different ciphertexts
  - **Status**: `sorry`
  - **Complexity**: Very High - cryptographic property
  - **Key challenge**: Proving collision resistance / non-linearity
  - **Note**: May require assumptions about cryptographic properties

---

## 🟡 Key Schedule Correctness Proofs (`Tests/RustRC5KeySchedule.lean`)

These proofs establish that the key schedule algorithm is correct.

### 1. Table Size Properties

- **`keyScheduleTableSize`** (Line 23-31)
  - **Status**: `sorry`
  - **Goal**: Prove `(keySchedule state key).subkeys.length = 2 * (state.r + 1)`
  - **Key challenge**: Proving `List.foldl` preserves length through iterations
  - **Dependencies**: `initSubkeysLength`, `keyScheduleMixPreservesLength`

- **`initSubkeysLength`** (Line 45-50)
  - **Status**: `sorry` (but has partial proof)
  - **Goal**: Prove `(initSubkeys wordSize rounds).length = 2 * (rounds + 1)`
  - **Key challenge**: Proving `List.foldl` with `List.set` preserves length
  - **Progress**: Has `rfl` at end, needs foldl preservation proof

- **`alignToWordsLength`** (Line 67-72)
  - **Status**: `sorry`
  - **Goal**: Prove `(alignToWords bytes wordSize).length = padKeyBytes bytes wordSize`
  - **Key challenge**: Proving `List.foldl` preserves length

### 2. Structure and Bounds Properties

- **`initSubkeysStructure`** (Line 33-42)
  - **Status**: `sorry`
  - **Goal**: Prove subkeys are bounded: `(initSubkeys wordSize rounds)[i]! < 1 <<< wordSize.toNat`
  - **Key challenge**: Case analysis on `List.foldl` and masking operations
  - **Dependencies**: Masking bounds proofs

- **`keyScheduleSubkeysBounded`** (Line 75-79)
  - **Status**: `sorry`
  - **Goal**: Prove all subkeys after key schedule are bounded
  - **Key challenge**: Proving `keyScheduleMix` preserves bounds through iterations
  - **Dependencies**: `keyScheduleMixAccumulatorBounds`

- **`keyScheduleMixAccumulatorBounds`** (Line 92-97)
  - **Status**: `sorry`
  - **Goal**: Prove mixing preserves accumulator bounds
  - **Key challenge**: Proving rotation and modAdd preserve bounds
  - **Dependencies**: Rotation bounds, modular arithmetic bounds

---

## 🟢 Utility Proofs (`Tests/RustRC5Utils.lean`)

These are helper proofs that support the main cryptographic proofs.

### 1. Modular Arithmetic

- **`modSubAddInverse`** (Line 48-49)
  - **Status**: `sorry`
  - **Goal**: Prove modular subtraction inverts modular addition
  - **Complexity**: Medium - requires case analysis on wrapping behavior
  - **Key challenge**: Handling wrap-around cases when `(a + b) % m < b`

- **`modOpsBounded`** (Line 60-66)
  - **Status**: `sorry` (partial)
  - **Goal**: Prove both `modAdd` and `modSub` preserve bounds
  - **Key challenge**: Proving `modSub` wrap-around case is bounded
  - **Progress**: `modAdd` case is proven, `modSub` wrap-around needs work

### 2. Masking Properties

- **`maskPreservesRange`** (Line 112-114)
  - **Status**: `sorry`
  - **Goal**: Prove `value &&& ((1 <<< maxBits) - 1) < 1 <<< maxBits`
  - **Key challenge**: Proving `x &&& y ≤ y` for bitwise AND
  - **Note**: This is a fundamental property that should be provable

### 3. Rotation Properties

- **`rotateRightInverse`** (Line 140-142)
  - **Status**: `sorry`
  - **Goal**: Prove rotate right inverts rotate left
  - **Complexity**: Medium - requires bit-level reasoning
  - **Key challenge**: Proving rotation operations are inverses modulo word size

- **`rotateModuloEquiv`** (Line 146-148)
  - **Status**: `sorry`
  - **Goal**: Prove rotation amount modulo preserves result
  - **Complexity**: Medium
  - **Key challenge**: Proving `rotateLeft value n = rotateLeft value (n % maxBits)`

- **`rotateByWordSizeIdentity`** (Line 152-154)
  - **Status**: `sorry`
  - **Goal**: Prove rotation by multiple of word size is identity
  - **Complexity**: Medium
  - **Key challenge**: Proving `rotateLeft value (k * maxBits) = value &&& mask`

- **`rotateCompose`** (Line 158-161)
  - **Status**: `sorry`
  - **Goal**: Prove composition of rotations combines amounts
  - **Complexity**: Medium-High
  - **Key challenge**: Proving `rotateLeft (rotateLeft v n) m = rotateLeft v ((n+m) % maxBits)`

- **`rotatePreservesMask`** (Line 165-168)
  - **Status**: `sorry`
  - **Goal**: Prove rotation preserves masked value
  - **Complexity**: Low-Medium
  - **Key challenge**: Proving both sides mask first, so equal

### 4. Bitwise Operations

- **`bitwiseOperationCorrectness`** (Line 99-101)
  - **Status**: `sorry` (partial)
  - **Goal**: Prove `a &&& max a 1 = a`
  - **Key challenge**: Case analysis on `max` definition
  - **Progress**: First 3 properties proven, last one needs case analysis

---

## 🔵 Main File Proofs (`Tests/RustRC5.lean`)

### 1. Structure Properties

- **`subkeyTableSize`** (Line 402-406)
  - **Status**: `sorry`
  - **Goal**: Prove `state.t = 2 * (state.r + 1)`
  - **Key challenge**: Proving default value is used or structure invariant holds
  - **Note**: This is a structural property that may need assumption

- **`keyScheduleTableSizeCorrect`** (Line 483-491)
  - **Status**: `sorry`
  - **Goal**: Prove `(keySchedule state key).t = 2 * (state.r + 1)`
  - **Key challenge**: Same as `subkeyTableSize` - structure preservation

- **`roundStructureValidity`** (Line 509-519)
  - **Status**: `sorry` (partial)
  - **Goal**: Prove `state.t = 2 * (state.r + 1) ∧ state.subkeys.length ≤ state.t`
  - **Key challenge**: Both conjuncts need proof
  - **Progress**: Structure is set up, needs completion

### 2. Algorithm Properties

- **`bytesToWordsLength`** (Line 385-389)
  - **Status**: `sorry`
  - **Goal**: Prove alignment preserves length
  - **Key challenge**: Proving `List.foldl` with `List.set` preserves length

- **`encryptRoundMasking`** (Line 392-396)
  - **Status**: `sorry`
  - **Goal**: Prove encryption round applies masking correctly
  - **Key challenge**: Using `maskPreservesRange` from utils
  - **Note**: Should be straightforward once `maskPreservesRange` is proven

- **`encryptMaskingConsistent`** (Line 452-456)
  - **Status**: `sorry`
  - **Goal**: Prove all encryption rounds maintain word size bounds
  - **Key challenge**: Proving through foldl iterations
  - **Dependencies**: `encryptRoundMasking`

---

## 📊 Proof Completion Priority

### Priority 1: Core Cryptographic Correctness
1. `encryptDecryptInverse` / `decryptEncryptInverse` - **CRITICAL**
2. `decryptionRecovery` - **CRITICAL**
3. `maskPreservesRange` - **HIGH** (used by many proofs)

### Priority 2: Key Schedule Correctness
4. `initSubkeysLength` - **HIGH** (foundation for key schedule)
5. `keyScheduleTableSize` - **HIGH**
6. `keyScheduleMixPreservesLength` - **MEDIUM** (already proven!)
7. `initSubkeysStructure` - **MEDIUM**
8. `keyScheduleSubkeysBounded` - **MEDIUM**

### Priority 3: Rotation Properties
9. `rotateRightInverse` - **MEDIUM**
10. `rotateModuloEquiv` - **MEDIUM**
11. `rotateCompose` - **MEDIUM**
12. `rotateByWordSizeIdentity` - **LOW-MEDIUM**
13. `rotatePreservesMask` - **LOW**

### Priority 4: Utility Proofs
14. `modSubAddInverse` - **MEDIUM**
15. `modOpsBounded` - **MEDIUM** (partial)
16. `bitwiseOperationCorrectness` - **LOW** (mostly done)
17. `bytesToWordsLength` - **LOW**
18. `encryptRoundMasking` - **LOW** (depends on maskPreservesRange)
19. `encryptMaskingConsistent` - **LOW**

### Priority 5: Structural Properties
20. `subkeyTableSize` - **LOW** (may need assumption)
21. `keyScheduleTableSizeCorrect` - **LOW** (may need assumption)
22. `roundStructureValidity` - **LOW** (may need assumptions)

---

## 🎯 Recommended Proof Strategy

### Phase 1: Foundation (Complete First)
1. **`maskPreservesRange`** - Fundamental property used everywhere
2. **`initSubkeysLength`** - Foundation for key schedule proofs
3. **`keyScheduleMixPreservesLength`** - Already done! ✅

### Phase 2: Rotation Properties
4. **`rotatePreservesMask`** - Simplest rotation proof
5. **`rotateModuloEquiv`** - Modulo property
6. **`rotateByWordSizeIdentity`** - Identity property
7. **`rotateRightInverse`** - Inverse property
8. **`rotateCompose`** - Composition property

### Phase 3: Key Schedule
9. **`keyScheduleTableSize`** - Using initSubkeysLength
10. **`initSubkeysStructure`** - Using masking bounds
11. **`keyScheduleSubkeysBounded`** - Using mixing bounds

### Phase 4: Core Cryptography
12. **`encryptDecryptInverse`** - Main correctness proof
13. **`decryptEncryptInverse`** - Symmetric proof
14. **`decryptionRecovery`** - Full correctness with key schedule

### Phase 5: Remaining Utilities
15. Complete remaining utility proofs as needed

---

## 📝 Notes

- Many proofs depend on `List.foldl` preserving properties through iterations
- Some proofs may require assumptions about structure default values
- Rotation proofs need bit-level reasoning which can be complex
- The encryption/decryption inverse proofs are the most complex and may require significant work
