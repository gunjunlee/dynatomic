import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic first-return maps

For the family `x ↦ x² + c`, the two derivatives of an orbit determine its
first return on a square-zero thickening. Specializing to `ZMod (p^2)` gives
both alternatives for the minimal period when the multiplier is one modulo
`p`. The numerical application uses a scalar point on the singular six-cycle.
-/

namespace Dynatomic

open Function

variable {A : Type*} [CommRing A]

/-- A member of the quadratic family. -/
def quadratic (c x : A) : A := x ^ 2 + c

/-- The derivative of the orbit with respect to the initial point. -/
def multiplier (c a : A) : ℕ → A
  | 0 => 1
  | n + 1 => 2 * (quadratic c)^[n] a * multiplier c a n

/-- The derivative of the orbit with respect to the parameter. -/
def parameterDerivative (c a : A) : ℕ → A
  | 0 => 0
  | n + 1 => 2 * (quadratic c)^[n] a * parameterDerivative c a n + 1

/-- Exact two-variable Taylor expansion for a square-zero increment. -/
theorem iterate_squareZero (c a e b v : A) (he : e ^ 2 = 0) (n : ℕ) :
    (quadratic (c + e * v))^[n] (a + e * b) =
      (quadratic c)^[n] a + e * (multiplier c a n * b + parameterDerivative c a n * v) := by
  induction n with
  | zero => simp [multiplier, parameterDerivative]
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    simp only [quadratic, multiplier, parameterDerivative]
    ring_nf
    simp [he]

theorem modulus_sq_zero (p : ℕ) : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- The displacement of a lifted point under a perturbed parameter, modulo `p²`. -/
theorem return_mod_sq (p n : ℕ) (c a b v T : ZMod (p ^ 2))
    (hT : (quadratic c)^[n] a = a + (p : ZMod (p ^ 2)) * T) :
    (quadratic (c + (p : ZMod (p ^ 2)) * v))^[n] (a + (p : ZMod (p ^ 2)) * b) =
      a + (p : ZMod (p ^ 2)) * (T + multiplier c a n * b + parameterDerivative c a n * v) := by
  rw [iterate_squareZero _ _ _ _ _ (modulus_sq_zero p), hT]
  ring

/-- When the multiplier acts as one on the infinitesimal ideal, successive
first returns on the fiber are translations by a constant displacement. -/
theorem iterate_return_blocks (n : ℕ) (c a e b v T : A) (he : e ^ 2 = 0)
    (hT : (quadratic c)^[n] a = a + e * T) (hM : e * multiplier c a n = e) (k : ℕ) :
    (quadratic (c + e * v))^[n * k] (a + e * b) =
      a + e * (b + (k : A) * (T + parameterDerivative c a n * v)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, iterate_squareZero _ _ _ _ _ he, hT]
    simp only [Nat.cast_succ]
    generalize parameterDerivative c a n = d
    generalize hm : multiplier c a n = m at *
    linear_combination (b + (k : A) * (T + d * v)) * hM

/-- Reduction modulo `p` semiconjugates the lifted and original maps. -/
def reduceMod (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

theorem reduceMod_semiconj (p : ℕ) (c v : ZMod (p ^ 2)) :
    Semiconj (reduceMod p) (quadratic (c + (p : ZMod (p ^ 2)) * v)) (quadratic (reduceMod p c)) := by
  intro x
  simp [quadratic, map_natCast, ZMod.natCast_self]

/-- The minimal period on a fiber is a multiple of the period downstairs. -/
private theorem period_dvd_of_semiconj {X Y : Type*} {f : X → X} {g : Y → Y}
    {r : X → Y} (h : Semiconj r f g) (x : X) :
    minimalPeriod g (r x) ∣ minimalPeriod f x :=
  (show IsPeriodicPt g (minimalPeriod f x) (r x) from
    ((h.iterate_right _ x).symm.trans (congrArg r (isPeriodicPt_minimalPeriod f x).eq))).minimalPeriod_dvd

/-- Minimal period after one lift with multiplier one modulo `p`. The product
`p * (T + R*v)` records the displacement in the square-zero ideal of `ZMod (p²)`. -/
theorem minimalPeriod_lift (p n : ℕ) (hp : Nat.Prime p) (hn : 0 < n)
    (c a b v T : ZMod (p ^ 2))
    (hbase : minimalPeriod (quadratic (reduceMod p c)) (reduceMod p a) = n)
    (hT : (quadratic c)^[n] a = a + (p : ZMod (p ^ 2)) * T) (hM : (p : ZMod (p ^ 2)) * multiplier c a n = p) :
    minimalPeriod (quadratic (c + (p : ZMod (p ^ 2)) * v)) (a + (p : ZMod (p ^ 2)) * b) =
      if (p : ZMod (p ^ 2)) * (T + parameterDerivative c a n * v) = 0 then n else n * p := by
  let f := quadratic (c + (p : ZMod (p ^ 2)) * v)
  let x := a + (p : ZMod (p ^ 2)) * b
  have hred : n ∣ minimalPeriod f x := by
    have h := period_dvd_of_semiconj (reduceMod_semiconj p c v) x
    simpa [x, f, ZMod.natCast_self, hbase] using h
  have blocks := iterate_return_blocks n c a (p : ZMod (p^2)) b v T (modulus_sq_zero p) hT hM
  have hstep : f^[n] x = x + (p : ZMod (p ^ 2)) * (T + parameterDerivative c a n * v) := by
    simpa [f, x, mul_add, add_assoc] using blocks 1
  split_ifs with hd
  · have hfix : IsPeriodicPt f n x := hstep.trans (by rw [hd, add_zero])
    exact Nat.dvd_antisymm hfix.minimalPeriod_dvd hred
  · have hclose : IsPeriodicPt f (n * p) x := by
      change (quadratic (c + (p : ZMod (p ^ 2)) * v))^[n * p] (a + (p : ZMod (p ^ 2)) * b) = a + (p : ZMod (p ^ 2)) * b
      rw [blocks, mul_add, ← mul_assoc, ← sq, modulus_sq_zero, zero_mul, add_zero]
    obtain ⟨k, hk⟩ := hred
    have hkdiv : k ∣ p := Nat.dvd_of_mul_dvd_mul_left hn (hk ▸ hclose.minimalPeriod_dvd)
    rcases (Nat.dvd_prime hp).mp hkdiv with hk1 | hkp
    · have hbad : IsPeriodicPt f n x := isPeriodicPt_iff_minimalPeriod_dvd.mpr (by simp [hk, hk1])
      exact (hd (add_left_cancel (hstep.symm.trans (hbad.eq.trans (add_zero x).symm)))).elim
    · simpa [hkp] using hk

/-- A finite certificate for a first return. Only the first `n` iterates
need to be evaluated. -/
theorem minimalPeriod_of_first_return {X : Type*} (f : X → X) (x : X) (n : ℕ)
    (hn : 0 < n) (hreturn : f^[n] x = x)
    (hshort : ∀ k : Fin n, k.val ≠ 0 → f^[k.val] x ≠ x) : minimalPeriod f x = n := by
  have hperiod : IsPeriodicPt f n x := hreturn
  apply le_antisymm (hperiod.minimalPeriod_le hn)
  by_contra! hlt
  exact hshort ⟨_, hlt⟩ (hperiod.minimalPeriod_pos hn).ne' (isPeriodicPt_minimalPeriod f x).eq

/-- The representative `7165658` of the singular six-cycle modulo
`8029187`. -/
theorem sixCycle_base :
    minimalPeriod (quadratic (6033011 : ZMod 8029187)) 7165658 = 6 := by
  apply minimalPeriod_of_first_return
  · decide
  · decide
  · decide

/-- Both first derivatives at the chosen point, reduced modulo the prime. -/
theorem sixCycle_singular :
    multiplier (6033011 : ZMod 8029187) 7165658 6 = 1 ∧
    parameterDerivative (6033011 : ZMod 8029187) 7165658 6 = 0 := by decide

/-- Every first-order lift of the point and parameter has period 48,175,122. -/
theorem sixCycle_lift (b v : ZMod (8029187 ^ 2)) :
    minimalPeriod (quadratic (6033011 + 8029187 * v)) (7165658 + 8029187 * b) = 48175122 := by
  have hbase :
      minimalPeriod (quadratic (reduceMod 8029187 6033011)) (reduceMod 8029187 7165658) = 6 := by
    simpa only [map_ofNat] using sixCycle_base
  have h := minimalPeriod_lift 8029187 6 (by norm_num1) (by decide)
    6033011 7165658 b v 2127075 hbase (by decide) (by decide)
  have hR : (8029187 : ZMod (8029187 ^ 2)) * parameterDerivative 6033011 7165658 6 = 0 := by decide
  have hD : (8029187 : ZMod (8029187 ^ 2)) * 2127075 ≠ 0 := by decide
  simpa only [Nat.cast_ofNat, mul_add, ← mul_assoc, hR, zero_mul, add_zero, if_neg hD] using h

end Dynatomic
