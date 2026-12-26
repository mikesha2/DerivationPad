/-
Soundness of the derivation pad's gestures.

Each drag in the pad replaces one line by another. This file states, for each kind of drag, the identity
it relies on and proves it in Lean 4 with Mathlib. Scalars are elements of an arbitrary field `F`
(so the results hold for real and complex quantities alike); statements about non-commuting quantities
are made in an arbitrary ring. A hypothesis such as `a ≠ 0` is exactly the condition the pad records on the step.

What this file does not do: it does not verify the JavaScript that carries the gestures out. That link is
covered by the test `test/soundness.js`, which applies every drag the engine offers to a corpus of
lines and checks numerically that the line before and the line after agree.
-/
import Mathlib

namespace DerivationPad

variable {F : Type*} [Field F]

/-! ### Sums and products -/

/-- A step rewrites one part of a line and leaves the rest alone: if the part is replaced by something equal,
the whole line keeps its value, whatever surrounds the part. -/
theorem rewrite_in_context {α β : Type*} (context : α → β) {part part' : α} (h : part = part') :
    context part = context part' :=
  congrArg context h

/-- Drag a term to another place in its sum. -/
theorem reorder_terms (a b c : F) : a + b + c = b + a + c := by ring

/-- Drag a commuting factor to another place in its product. -/
theorem reorder_factors (a b c : F) : a * b * c = b * a * c := by ring

/-- Drag a common factor out of a sum. -/
theorem factor_out (a b c : F) : a * b + a * c = a * (b + c) := by ring

/-- Drag a factor onto a sum. -/
theorem distribute (a b c : F) : a * (b + c) = a * b + a * c := by ring

/-- Drag one term onto a like term. -/
theorem combine_like_terms (c₁ c₂ r : F) : c₁ * r + c₂ * r = (c₁ + c₂) * r := by ring

/-- Drag one power onto another power of the same base. -/
theorem combine_powers (a : F) (m n : ℕ) : a ^ m * a ^ n = a ^ (m + n) := (pow_add a m n).symm

/-- Drag a lone term out of a sum that does not contain it: the other term is divided by it. -/
theorem factor_out_lone_term (a b : F) (ha : a ≠ 0) : a + b = a * (1 + b / a) := by
  field_simp

/-- The same with a factor of one term and any other term. -/
theorem factor_out_dividing (a x c : F) (ha : a ≠ 0) : a * x + c = a * (x + c / a) := by
  field_simp

/-! ### Fractions -/

/-- Drag a factor onto its copy across the fraction bar. -/
theorem cancel_common_factor (a b d : F) (ha : a ≠ 0) : (a * b) / (a * d) = b / d :=
  mul_div_mul_left b d ha

/-- Drag one fraction onto another with the same denominator. -/
theorem combine_same_denominator (b c d : F) : b / d + c / d = (b + c) / d := by ring

/-- Drag one fraction onto another. -/
theorem combine_fractions (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  field_simp

/-- Drag a factor onto the numerator of a neighbouring fraction. -/
theorem multiply_into_numerator (s n d : F) : s * (n / d) = (s * n) / d := by ring

/-- Drag a factor onto the denominator of a neighbouring fraction that contains it. -/
theorem cancel_against_neighbour (c t v : F) (hc : c ≠ 0) : c * t * (v / c) = t * v := by
  field_simp

/-- Nested fractions: equal factors on opposite sides of the overall fraction cancel. -/
theorem cancel_nested (a b c : F) (hb : b ≠ 0) (hc : c ≠ 0) : (a / b) / (c / b) = a / c := by
  field_simp

/-- Nested fractions, one level deeper on each side. -/
theorem cancel_nested_deep (a b c e f : F) (hb : b ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hc : c ≠ 0) :
    (a / (b * e)) / (c / (b * f)) = (a / e) / (c / f) := by
  field_simp

/-- Drag a denominator factor out in front of a nested fraction. -/
theorem take_out_in_front_inverse (x c t : F) : (x / c) / t = (1 / c) * (x / t) := by ring

/-- Drag a numerator factor out in front of a fraction. -/
theorem take_out_in_front (a b c : F) : a * (b / c) = b * (a * (1 / c)) := by ring

/-- Drag a numerator factor over to a neighbouring fraction. -/
theorem move_factor_between_fractions (v x c t : F) : (1 / c) * ((v * x) / t) = (v / c) * (x / t) := by
  ring

/-- Drag a denominator factor over to a neighbouring fraction. -/
theorem move_divisor_between_fractions (v x c t : F) : (1 / c) * ((v * x) / t) = (1 / (c * t)) * (v * x) := by
  ring

/-! ### Equations -/

/-- Drag a term across the equals sign. -/
theorem move_term_across (a b c : F) (h : a + b = c) : a = c - b := eq_sub_of_add_eq h

/-- Drag a factor across the equals sign. -/
theorem divide_both_sides (a b c : F) (ha : a ≠ 0) (h : a * b = c) : b = c / a := by
  rw [← h]; field_simp

/-- An operation chip dropped on the equals sign acts on both sides. -/
theorem apply_to_both_sides {α β : Type*} (f : α → β) {x y : α} (h : x = y) : f x = f y :=
  congrArg f h

/-! ### Quantities that do not commute -/

/-- Drag one operator past its neighbour: the commutator appears. -/
theorem swap_noncommuting {R : Type*} [Ring R] (A B : R) : A * B = B * A + (A * B - B * A) := by
  abel

/-- A factor is taken out of a sum of operator products on the side it stands on. -/
theorem factor_out_left {R : Type*} [Ring R] (A B C : R) : A * B + A * C = A * (B + C) :=
  (mul_add A B C).symm

theorem factor_out_right {R : Type*} [Ring R] (A B C : R) : B * A + C * A = (B + C) * A :=
  (add_mul B C A).symm

/-! ### Index notation -/

/-- Drag a Kronecker delta onto a factor that shares an index: the sum over that index collapses. -/
theorem contract_delta {n : ℕ} (x : Fin n → F) (i : Fin n) :
    ∑ j, (if i = j then (1 : F) else 0) * x j = x i := by
  simp

/-- The Kronecker delta contracted with itself gives the dimension. -/
theorem delta_trace (n : ℕ) : ∑ i : Fin n, (if i = i then (1 : F) else 0) = (n : F) := by
  simp

/-- The Levi-Civita symbol in three dimensions. -/
def eps (i j k : Fin 3) : ℤ :=
  (((j : ℤ) - i) * ((k : ℤ) - i) * ((k : ℤ) - j)) / 2

/-- Drag one epsilon onto another that shares an index. -/
theorem contract_eps_eps (j k m n : Fin 3) :
    ∑ i, eps i j k * eps i m n =
      (if j = m then 1 else 0) * (if k = n then 1 else 0) - (if j = n then 1 else 0) * (if k = m then 1 else 0) := by
  revert j k m n
  decide

/-- Drag the metric onto its inverse: a Kronecker delta is left. -/
theorem metric_with_inverse {n : ℕ} (g : Matrix (Fin n) (Fin n) F) [Invertible g] : g⁻¹ * g = 1 :=
  Matrix.inv_mul_of_invertible g

/-- Lowering an index with the metric and raising it again returns the original components. -/
theorem raise_after_lower {n : ℕ} (g : Matrix (Fin n) (Fin n) F) [Invertible g] (v : Fin n → F) :
    g⁻¹.mulVec (g.mulVec v) = v := by
  simp [Matrix.mulVec_mulVec]

/-! ### Calculus gestures -/

/-- Drag a derivative sign onto a product. -/
theorem derivative_onto_product (f g : ℝ → ℝ) (x : ℝ) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun y => f y * g y) x = deriv f x * g x + f x * deriv g x :=
  deriv_mul hf hg

/-- Drag a derivative sign onto a sum. -/
theorem derivative_onto_sum (f g : ℝ → ℝ) (x : ℝ) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun y => f y + g y) x = deriv f x + deriv g x :=
  deriv_add hf hg

/-- Drag a constant factor out of a derivative. -/
theorem constant_out_of_derivative (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y => c * f y) x = c * deriv f x :=
  deriv_const_mul_field c

/-- Drag a derivative sign onto a composite function. -/
theorem derivative_onto_composite (f g : ℝ → ℝ) (x : ℝ) (hf : DifferentiableAt ℝ f (g x))
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun y => f (g y)) x = deriv f (g x) * deriv g x :=
  deriv_comp x hf hg

/-- Drag a constant factor out of an integral. -/
theorem constant_out_of_integral (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in a..b, c * f x = c * ∫ x in a..b, f x :=
  intervalIntegral.integral_const_mul c f

/-- Drag an integral sign onto a sum. -/
theorem split_integral (f g : ℝ → ℝ) (a b : ℝ) (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b) :
    ∫ x in a..b, (f x + g x) = (∫ x in a..b, f x) + ∫ x in a..b, g x :=
  intervalIntegral.integral_add hf hg

/-- Drag a quantity that does not depend on the variable onto a derivative sign. -/
theorem derivative_of_constant (c : ℝ) (x : ℝ) : deriv (fun _ : ℝ => c) x = 0 :=
  deriv_const x c

end DerivationPad
