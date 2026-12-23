import Mathlib.Tactic

/-!
# Formal Certification for General-Moduli Non-Vanishing Beyond 3/8, 5/13, and 2/5

Companion Lean 4 formalization to:
  "Breaking the 3/8-Barrier for Central Non-Vanishing of Dirichlet L-Functions
   Modulo Every Admissible Conductor"

We formally certify, with zero `sorry` and standard axioms only:
1. The Exhaustive 4-Case Powerful-Part Decomposition Lemma (for arbitrary
   non-increasing prime-exponent lists of `P(q)`).
2. All uniform exponent-saving inequalities across Cases I--IV (both `δ = 1/200, θ₃ = 17/50`
   and `δ = 1/400, θ₃ = 69/200`) and Theorem 1.3 (`s ≈ q^{1/3}`).
3. Exact 3x3 Gram-system and Cauchy-Schwarz algebraic certificates for:
   - Theorem 1.1(i):  `743199 / 1980064 = 3/8 + 675 / 1980064 > 3/8` (all admissible `q`, linear);
   - Theorem 1.1(ii): `1187024556659167399 / 3161865267962841389 > 3/8` (all admissible `q`, quad);
   - Theorem 1.2:     `2393605 / 6223013 = 5/13 + 1800 / 80899169 > 5/13` (`P(q) ≤ q^{1/2}`);
   - Theorem 1.3:     `123935 / 309833 = 2/5 + 9 / 1549165 > 2/5` and
                      `495767755631 / 1239400949417 > 2/5` (`s ≈ q^{1/3}`);
   - Theorem 1.4:     `667 / 1778 = 3/8 + 1 / 7112 > 3/8` (`a = 1/2` hybrid) and universal
                      strict positivity of the Schur residual `(t3 - t2)^4 / (12 * (1 + t1 + t2))`.
-/

namespace GeneralModuliNonvanishing

/-! ## Section 1: Exhaustive 4-Case Powerful-Part Decomposition Lemma -/

/-- Helper lemma on prefix sums of a list whose elements are bounded above by `B`
and whose total sum exceeds `T`. Either some prefix sum lands in `[T, U]` or some
element exceeds `U - T`. -/
lemma prefix_jump_dichotomy :
    ∀ (xs : List ℝ) (acc T U : ℝ),
      acc < T →
      acc + xs.sum > T →
      (∃ k ≤ xs.length, T ≤ acc + (xs.take k).sum ∧ acc + (xs.take k).sum ≤ U) ∨
      (∃ x ∈ xs, U - T < x) := by
  intro xs
  induction xs with
  | nil =>
      intro acc T U hacc hsum
      simp at hsum
      linarith
  | cons a tl ih =>
      intro acc T U hacc hsum
      by_cases ha : acc + a < T
      · have hsum' : (acc + a) + tl.sum > T := by
          simp only [List.sum_cons] at hsum
          linarith
        rcases ih (acc + a) T U ha hsum' with ⟨k, hk, hlo, hhi⟩ | ⟨x, hx, hbig⟩
        · left
          refine ⟨k + 1, Nat.succ_le_succ hk, ?_, ?_⟩
          · simp only [List.take_succ_cons, List.sum_cons]
            linarith
          · simp only [List.take_succ_cons, List.sum_cons]
            linarith
        · right
          exact ⟨x, List.mem_cons_of_mem a hx, hbig⟩
      · push Not at ha
        by_cases hU : acc + a ≤ U
        · left
          refine ⟨1, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
          · simpa using ha
          · simpa using hU
        · push Not at hU
          right
          refine ⟨a, List.mem_cons_self, ?_⟩
          linarith

/-- **Exhaustive 4-Case Powerful-Part Decomposition Lemma.**
Let `xs` be the list of `log_q(p)` for the prime divisors of `P(q)` with multiplicity,
sorted in non-increasing order (`List.Pairwise (· ≥ ·) xs`), and fix `0 < δ ≤ 1/100`.
Then at least one of four exhaustive cases holds:
  (I)   `xs.sum ≤ 3/5 - 4*δ` (small powerful part);
  (II)  some prefix sum (hence some divisor `s ∣ P(q)`) lies in `[1/5 + δ, 2/5 - δ]`;
  (III) some prime exponent in `xs` exceeds `2/5 - δ`;
  (IV)  `xs` is nonempty and its largest prime exponent `p₁` satisfies
        `1/5 - 2*δ < p₁ ∧ p₁ < 1/5 + δ`. -/
theorem four_case_powerful_partition
    (xs : List ℝ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hsorted : xs.Pairwise (· ≥ ·)) :
    (xs.sum ≤ 3 / 5 - 4 * δ) ∨
    (∃ k ≤ xs.length, 1 / 5 + δ ≤ (xs.take k).sum ∧ (xs.take k).sum ≤ 2 / 5 - δ) ∨
    (∃ x ∈ xs, 2 / 5 - δ < x) ∨
    (∃ p₁ tl, xs = p₁ :: tl ∧ 1 / 5 - 2 * δ < p₁ ∧ p₁ < 1 / 5 + δ) := by
  by_cases hI : xs.sum ≤ 3 / 5 - 4 * δ
  · exact Or.inl hI
  push Not at hI
  by_cases hIII : ∃ x ∈ xs, 2 / 5 - δ < x
  · exact Or.inr (Or.inr (Or.inl hIII))
  push Not at hIII
  have hsum_gt : 0 + xs.sum > 1 / 5 + δ := by linarith
  have h0_lt : (0 : ℝ) < 1 / 5 + δ := by linarith
  rcases prefix_jump_dichotomy xs 0 (1 / 5 + δ) (2 / 5 - δ) h0_lt hsum_gt with
    ⟨k, hk, hlo, hhi⟩ | ⟨x, hx, hbig⟩
  · refine Or.inr (Or.inl ⟨k, hk, ?_, ?_⟩)
    · linarith
    · linarith
  · cases xs with
    | nil => simp at hx
    | cons p₁ tl =>
        have hp1_ge_x : p₁ ≥ x := by
          rcases List.mem_cons.mp hx with rfl | hxtl
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsorted).1 x hxtl
        have hp1_lo : 1 / 5 - 2 * δ < p₁ := by linarith
        by_cases hp1_in : 1 / 5 + δ ≤ p₁
        · refine Or.inr (Or.inl ⟨1, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩)
          · simpa using hp1_in
          · have hp1_le : p₁ ≤ 2 / 5 - δ := hIII p₁ List.mem_cons_self
            simpa using hp1_le
        · push Not at hp1_in
          exact Or.inr (Or.inr (Or.inr ⟨p₁, tl, rfl, hp1_lo, hp1_in⟩))

/-! ## Section 2: Uniform Exponent Inequalities for Cases I--IV and Theorem 1.3 -/

/-- Case III short-column Schatten `S⁴` exponent inequalities (DPC v3 `Prop. 9.5` with `V < p`)
hold uniformly with explicit strict slack for any `δ, θ₃` satisfying `2*θ₃ + 1/10 < 4/5 - 2*δ`,
`θ₃ ≤ 3/8`, `δ ≤ 1/100`. -/
theorem case_III_short_column_exponents
    (δ θ₃ a t b lam : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hθ3_hi : 2 * θ₃ + 1 / 10 < 4 / 5 - 2 * δ)
    (ha_lo : 2 / 5 - δ ≤ a)
    (ht_lo : 2 * a ≤ t) (ht_hi : t ≤ 1)
    (hb_lo : 0 ≤ b) (hb_hi : b ≤ 1 - t)
    (hlam_lo : 1 / 10 ≤ lam) (hlam_hi : lam ≤ θ₃) :
    let z₃ := θ₃ + 1 / 10
    let pref := 3 * t / 2 - a - 3 / 2 - b / 2
    let v := z₃ - lam
    let h₁_lg := b + z₃ + lam + a - 1
    -- Range hypotheses U < Q and V < p:
    (b + z₃ + lam - 1 < 0) ∧
    (v - a < 0) ∧
    -- Large-row exponents (h₁ = b + z₃ + lam + a - 1):
    (pref + (v + 2 * a + h₁_lg) / 4 < 0) ∧
    (pref + (v + 2 * a + 2 * h₁_lg) / 4 < 0) ∧
    (pref + (v + 5 * a / 2 + 3 * h₁_lg / 2) / 4 < 0) ∧
    -- Small-row exponents (h₁ = 0):
    (pref + (v + 2 * a) / 4 < 0) ∧
    (pref + (v + 5 * a / 2) / 4 < 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Case IV unswapped DPC v3 `Prop. 9.1` + complete-operator exponent inequalities for `M₁₃`
and `max(f(w), f(2w)) ≥ 3/5` for `M₁₂`. -/
theorem case_IV_factorable_exponents
    (δ θ₃ w lam : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100)
    (hθ3_hi : 2 * θ₃ + 1 / 10 < 4 / 5 - 2 * δ)
    (hw_lo : 1 / 5 - 2 * δ ≤ w) (hw_hi : w ≤ 1 / 5 + δ)
    (hlam_lo : 1 / 10 ≤ lam) (hlam_hi : lam ≤ θ₃) :
    let z₃ := θ₃ + 1 / 10
    -- M₁₃ Prop 8.1 (unswapped, s₁₃ = p₁ = q^w):
    ((lam + w + z₃ - 1) / 2 < 0) ∧
    (w / 4 + z₃ - 3 / 4 < 0) ∧
    (-lam / 2 - w / 4 + z₃ / 2 - 1 / 4 < 0) ∧
    -- M₁₃ complete-operator tails (Q ≤ q^{1 - δ_Q}):
    ((z₃ + lam) / 2 - 1 / 2 < 0) ∧
    ((z₃ - lam) / 2 - 1 / 2 < 0) ∧
    (z₃ - 1 < 0) ∧
    -- M₁₂ choice s₁₂ ∈ {p₁, p₁²} achieves z = 3/5:
    (max (min (1 - w) (min ((3 - w) / 4) ((1 + w) / 2)))
         (min (1 - 2 * w) (min ((3 - 2 * w) / 4) ((1 + 2 * w) / 2))) ≥ 3 / 5) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · by_cases hw : w ≤ 1 / 5
    · refine le_trans ?_ (le_max_right _ _)
      refine le_min (by linarith) (le_min (by linarith) (by linarith))
    · refine le_trans ?_ (le_max_left _ _)
      refine le_min (by linarith) (le_min (by linarith) (by linarith))

/-- Concrete parameter slack verification for Theorem 1.1(i) (`δ = 1/200, θ₃ = 17/50`)
and Theorem 1.1(ii) (`δ = 1/400, θ₃ = 69/200`). -/
theorem thm11_parameter_slacks :
    (2 * (17 / 50 : ℝ) + 1 / 10 < 4 / 5 - 2 * (1 / 200)) ∧
    ((1 / 2 : ℝ) + 17 / 50 < 1) ∧
    (2 * (69 / 200 : ℝ) + 1 / 10 < 4 / 5 - 2 * (1 / 400)) ∧
    ((1 / 2 : ℝ) + 69 / 200 < 1) := by
  norm_num

/-- Exponent verification for Theorem 1.3 (`s ≈ q^{1/3}`, `θ_long = 1/2`, `θ_short = 1/6`, `θ₃ < 1/4`). -/
theorem thm13_exponents_third_divisor
    (θ₃ w lam : ℝ)
    (hθ3_hi : 2 * θ₃ + w + 1 / 6 < 1)
    (hw_lo : 1 / 4 ≤ w)
    (hlam_lo : 1 / 6 ≤ lam) (hlam_hi : lam ≤ θ₃) :
    let z₃ := θ₃ + 1 / 6
    ((lam + w + z₃ - 1) / 2 < 0) ∧
    (w / 4 + z₃ - 3 / 4 < 0) ∧
    (-lam / 2 - w / 4 + z₃ / 2 - 1 / 4 < 0) ∧
    (1 / 2 + θ₃ < 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## Section 3: Exact 3x3 Gram Certificates & Cauchy-Schwarz Lower Bounds -/

/-- General 3-channel Cauchy-Schwarz optimality identity: if a symmetric `3×3` Gram matrix `G`
satisfies `G c = b` with `b · c > 0`, then `(b · c)² / (cᵀ G c) = b · c`. -/
theorem cauchy_schwarz_three_piece
    (g11 g12 g13 g22 g23 g33 b1 b2 b3 c1 c2 c3 : ℚ)
    (h1 : g11 * c1 + g12 * c2 + g13 * c3 = b1)
    (h2 : g12 * c1 + g22 * c2 + g23 * c3 = b2)
    (h3 : g13 * c1 + g23 * c2 + g33 * c3 = b3)
    (hpos : 0 < b1 * c1 + b2 * c2 + b3 * c3) :
    let quad :=
      c1 * (g11 * c1 + g12 * c2 + g13 * c3) +
      c2 * (g12 * c1 + g22 * c2 + g23 * c3) +
      c3 * (g13 * c1 + g23 * c2 + g33 * c3)
    (b1 * c1 + b2 * c2 + b3 * c3) ^ 2 / quad = b1 * c1 + b2 * c2 + b3 * c3 := by
  dsimp only
  rw [h1, h2, h3]
  have hne : c1 * b1 + c2 * b2 + c3 * b3 ≠ 0 := by linarith
  have heq : c1 * b1 + c2 * b2 + c3 * b3 = b1 * c1 + b2 * c2 + b3 * c3 := by ring
  rw [heq]
  field_simp [hne]

/-- **Theorem 1.1(i)** (all admissible `q`, linear `P_long`, `δ = 1/200`, `θ₃ = 17/50`):
Certifies `G c = b`, `b · c = 743199/1980064 = 3/8 + 675/1980064 > 3/8`, and
Case I (`121/321`) > Case II (`241/641`) > Cases III/IV (`743199/1980064`). -/
theorem thm11_i_certificate :
    let g11 : ℚ := 3
    let g12 : ℚ := 1
    let g13 : ℚ := 2304 / 390625
    let g22 : ℚ := 11
    let g23 : ℚ := 72 / 15625
    let g33 : ℚ := 121878 / 1220703125
    let b3  : ℚ := 36 / 15625
    let c1  : ℚ := 1222825 / 3960128
    let c2  : ℚ := 5711 / 92096
    let c3  : ℚ := 1953125 / 990032
    (g11 * c1 + g12 * c2 + g13 * c3 = 1) ∧
    (g12 * c1 + g22 * c2 + g23 * c3 = 1) ∧
    (g13 * c1 + g23 * c2 + g33 * c3 = b3) ∧
    (c1 + c2 + b3 * c3 = 743199 / 1980064) ∧
    ((743199 / 1980064 : ℚ) = 3 / 8 + 675 / 1980064) ∧
    ((3 / 8 : ℚ) < 743199 / 1980064) ∧
    ((743199 / 1980064 : ℚ) < 241 / 641) ∧
    ((241 / 641 : ℚ) < 121 / 321) := by
  norm_num

/-- **Theorem 1.1(ii)** (all admissible `q`, quadratic `P_long` with `α = -1/32`, `δ = 1/400`, `θ₃ = 69/200`):
Certifies `G c = b`, `b · c = 1187024556659167399/3161865267962841389 > 3/8`, and
Case I (`241/641`) > Case II (`481/1281`) > Cases III/IV. -/
theorem thm11_ii_certificate :
    let g11 : ℚ := 4609 / 1536
    let g12 : ℚ := 1
    let g13 : ℚ := 474113587451 / 76800000000000
    let g22 : ℚ := 11
    let g23 : ℚ := 117649 / 24000000
    let g33 : ℚ := 633661161119 / 5760000000000000
    let b3  : ℚ := 117649 / 48000000
    let c1  : ℚ := 973946100014400000 / 3161865267962841389
    let c2  : ℚ := 195751361628767399 / 3161865267962841389
    let c3  : ℚ := 346397568000000000000 / 154931398130179228061
    (g11 * c1 + g12 * c2 + g13 * c3 = 1) ∧
    (g12 * c1 + g22 * c2 + g23 * c3 = 1) ∧
    (g13 * c1 + g23 * c2 + g33 * c3 = b3) ∧
    (c1 + c2 + b3 * c3 = 1187024556659167399 / 3161865267962841389) ∧
    ((3 / 8 : ℚ) < 1187024556659167399 / 3161865267962841389) ∧
    ((1187024556659167399 / 3161865267962841389 : ℚ) < 481 / 1281) ∧
    ((481 / 1281 : ℚ) < 241 / 641) := by
  norm_num

/-- **Theorem 1.2** (`P(q) ≤ q^{1/2}`, including all squarefree `q` and density-1 moduli):
Certifies `2393605/6223013 = 5/13 + 1800/80899169 > 5/13`. -/
theorem thm12_certificate :
    let g11 : ℚ := 2511768621611 / 685024734603
    let g12 : ℚ := 1
    let g13 : ℚ := 450261 / 489319424
    let g22 : ℚ := 5
    let g23 : ℚ := 1 / 1536
    let g33 : ℚ := 179 / 23592960
    let b3  : ℚ := 1 / 3072
    let c1  : ℚ := 1433553 / 6223013
    let c2  : ℚ := 956452 / 6223013
    let c3  : ℚ := 11059200 / 6223013
    (g11 * c1 + g12 * c2 + g13 * c3 = 1) ∧
    (g12 * c1 + g22 * c2 + g23 * c3 = 1) ∧
    (g13 * c1 + g23 * c2 + g33 * c3 = b3) ∧
    (c1 + c2 + b3 * c3 = 2393605 / 6223013) ∧
    ((2393605 / 6223013 : ℚ) = 5 / 13 + 1800 / 80899169) ∧
    ((5 / 13 : ℚ) < 2393605 / 6223013) := by
  norm_num

/-- **Theorem 1.3(i)–(ii)** (divisor `s ∣ P(q)` near `q^{1/3}`, including `q = r p²`, `p^{4-η} ≤ r ≤ p^{4+η}`):
Certifies linear `123935/309833 = 2/5 + 9/1549165 > 2/5` and quadratic `495767755631/1239400949417 > 2/5`. -/
theorem thm13_certificate :
    -- Linear P_long
    ((3 : ℚ) * (92892 / 309833) + 1 * (30971 / 309833) + (31 / 124416) * (746496 / 309833) = 1) ∧
    ((1 : ℚ) * (92892 / 309833) + 7 * (30971 / 309833) + (1 / 5184) * (746496 / 309833) = 1) ∧
    ((31 / 124416 : ℚ) * (92892 / 309833) + (1 / 5184) * (30971 / 309833) +
      (55 / 53747712) * (746496 / 309833) = 1 / 10368) ∧
    ((92892 / 309833 : ℚ) + 30971 / 309833 + (1 / 10368) * (746496 / 309833) = 123935 / 309833) ∧
    ((123935 / 309833 : ℚ) = 2 / 5 + 9 / 1549165) ∧
    -- Quadratic P_long (α = -1/400)
    ((720001 / 240000 : ℚ) * (371578440000 / 1239400949417) +
      1 * (123888775631 / 1239400949417) +
      (61913 / 248832000) * (3115998720000 / 1239400949417) = 1) ∧
    ((1 : ℚ) * (371578440000 / 1239400949417) +
      7 * (123888775631 / 1239400949417) +
      (1 / 5184) * (3115998720000 / 1239400949417) = 1) ∧
    ((61913 / 248832000 : ℚ) * (371578440000 / 1239400949417) +
      (1 / 5184) * (123888775631 / 1239400949417) +
      (55 / 53747712) * (3115998720000 / 1239400949417) = 1 / 10368) ∧
    ((371578440000 / 1239400949417 : ℚ) + 123888775631 / 1239400949417 +
      (1 / 10368) * (3115998720000 / 1239400949417) = 495767755631 / 1239400949417) ∧
    ((2 / 5 : ℚ) < 123935 / 309833) ∧
    ((123935 / 309833 : ℚ) < 495767755631 / 1239400949417) := by
  norm_num

/-- **Theorem 1.4** (hybrid `q = r p²`, `r ≤ p^a`, `0 ≤ a < 1`):
Certifies the concrete `a = 1/2` benchmark `667/1778 = 3/8 + 1/7112 > 3/8`, and
universal strict positivity of the linear-weight Schur residual for every `t₃ > t₂ > 0`. -/
theorem thm14_hybrid_certificate :
    ((7 / 2 : ℚ) * (1104 / 4445) + 1 * (1107 / 8890) + (11 / 3000) * (1500 / 889) = 1) ∧
    ((1 : ℚ) * (1104 / 4445) + 6 * (1107 / 8890) + (1 / 375) * (1500 / 889) = 1) ∧
    ((11 / 3000 : ℚ) * (1104 / 4445) + (1 / 375) * (1107 / 8890) +
      (151 / 2812500) * (1500 / 889) = 1 / 750) ∧
    ((1104 / 4445 : ℚ) + 1107 / 8890 + (1 / 750) * (1500 / 889) = 667 / 1778) ∧
    ((667 / 1778 : ℚ) = 3 / 8 + 1 / 7112) ∧
    ((3 / 8 : ℚ) < 667 / 1778) := by
  norm_num

theorem universal_schur_residual_pos (t₁ t₂ t₃ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hgap : t₂ < t₃) :
    0 < (t₃ - t₂) ^ 4 / (12 * (1 + t₁ + t₂)) := by
  positivity

#print axioms four_case_powerful_partition
#print axioms case_III_short_column_exponents
#print axioms case_IV_factorable_exponents
#print axioms thm11_i_certificate
#print axioms thm11_ii_certificate
#print axioms thm12_certificate
#print axioms thm13_certificate
#print axioms thm14_hybrid_certificate
#print axioms universal_schur_residual_pos

end GeneralModuliNonvanishing
