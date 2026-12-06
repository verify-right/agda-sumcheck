{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
module Ring.DensePolynomial (R : CommutativeRing 0ℓ 0ℓ) where

open import Polynomial.Dense R public
