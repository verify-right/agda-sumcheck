{-# OPTIONS --safe --without-K #-}
module Modular.Operations where

open import Data.Bool.Base using (Bool)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Ring.Verifier using (Operations; MkOperations)

-- Residue arithmetic modulo p = k + 2 (agda-number-theory).
open import Modular.Base public using (modulus; normalize; negative; same)

-- Raw natural + and * are valid operations on residue representatives.
-- Interpolation normalizes at each round, preventing growth across rounds.
operations : ℕ → Operations ℕ
operations k = MkOperations 1 _+_ _*_ (negative k) (normalize k) (same k)
