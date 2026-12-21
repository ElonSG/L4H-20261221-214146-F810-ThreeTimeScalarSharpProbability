import Target

open scoped Matrix

/-- Replace an imperfect final detector by the effective absolute correlation
    `z = 1-b+b*y`. Its squared transverse capacity dominates the original
    detector's capacity. This avoids differentiating the expression. -/
theorem tt_effective_capacity (b y : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ 1-b+b*y ∧ 1-b+b*y ≤ 1 ∧
    b^2*(1-y^2) ≤ 1-(1-b+b*y)^2 := by
  have hbny : 0 ≤ b*(1-y) := mul_nonneg hb (sub_nonneg.mpr hy1)
  have hby : 0 ≤ b*y := mul_nonneg hb hy
  have hcap : 0 ≤ 2*b*(1-b)*(1-y) := by positivity
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith only [hcap]

/-- tt_A squared-product constraint gives a sharp bound on the product of the
    two longitudinal factors, attained at equal absolute correlations. -/
theorem tt_equal_correlation_bound (x z k : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (h : k^2 ≤ (1-x^2)*(1-z^2)) :
    (1+x)*(1+z) ≤ (1+Real.sqrt (1-k))^2 := by
  have hxz0 : 0 ≤ x*z := mul_nonneg hx hz
  have hxz1 : x*z ≤ 1 := calc
    x*z ≤ 1*z := mul_le_mul_of_nonneg_right hx1 hz
    _ = z := one_mul _
    _ ≤ 1 := hz1
  have hkxz : k^2 ≤ (1-x*z)^2 := by nlinarith only [h,sq_nonneg (x-z)]
  have hkxz' : k ≤ 1-x*z := (sq_le_sq₀ hk (sub_nonneg.mpr hxz1)).mp hkxz
  have hb : 1+x*z ≤ 2-k := by linarith only [hkxz']
  have hbsq : (1+x*z)^2 ≤ (2-k)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr hb
  have hsumSq : (x+z)^2 ≤ 4*(1-k) := by
    calc
      (x+z)^2 = (1+x*z)^2 - (1-x^2)*(1-z^2) := by ring
      _ ≤ (2-k)^2-k^2 := sub_le_sub hbsq h
      _ = 4*(1-k) := by ring
  have hs : 0 ≤ Real.sqrt (1-k) := Real.sqrt_nonneg _
  have hss : (Real.sqrt (1-k))^2 = 1-k := Real.sq_sqrt (by linarith)
  have hsum : x+z ≤ 2*Real.sqrt (1-k) := by
    apply (sq_le_sq₀ (by linarith) (by positivity)).mp
    nlinarith only [hsumSq,hss]
  nlinarith only [hkxz',hsum,hss]

/-- The upper tt_probability bound in Appendix tt_A of Carli, Melegari and Solinas,
    with the final measurement bias already optimized. -/
theorem tt_probability_bound (x y b v : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1/4)
    (h : (4*v)^2 ≤ b^2*(1-x^2)*(1-y^2)) :
    (1+x)*(2-b+b*y)/8 ≤ tt_optimalGuess v := by
  obtain ⟨hz,hz1,hcap⟩ := tt_effective_capacity b y hb hb1 hy hy1
  have hxcap : 0 ≤ 1-x^2 := by nlinarith only [hx,hx1,mul_nonneg hx (sub_nonneg.mpr hx1)]
  have hk : (4*v)^2 ≤ (1-x^2)*(1-(1-b+b*y)^2) := by
    calc
      (4*v)^2 ≤ b^2*(1-x^2)*(1-y^2) := h
      _ = (1-x^2)*(b^2*(1-y^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap hxcap
  have hbnd := tt_equal_correlation_bound x (1-b+b*y) (4*v) hx hx1 hz hz1
    (by linarith) (by linarith) hk
  unfold tt_optimalGuess
  linarith only [hbnd]

/-- tt_A projective final measurement and equal correlations attain the bound
    for every tt_violation in the closed physical interval. -/
theorem tt_probability_bound_attained (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1/4) :
    ∃ x y b : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
      (4*v)^2 = b^2*(1-x^2)*(1-y^2) ∧
      (1+x)*(2-b+b*y)/8 = tt_optimalGuess v := by
  let tt_t := Real.sqrt (1-4*v)
  have ht : 0 ≤ tt_t := Real.sqrt_nonneg _
  have hts : tt_t^2 = 1-4*v := Real.sq_sqrt (by linarith)
  have ht1 : tt_t ≤ 1 := (sq_le_sq₀ ht (by norm_num)).mp (by nlinarith only [hts,hv])
  refine ⟨tt_t,tt_t,1,ht,ht1,ht,ht1,by norm_num,le_rfl,?_,?_⟩
  · rw [hts]; ring
  · simp only [tt_optimalGuess, tt_t]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨tt_probability_bound,tt_probability_bound_attained⟩
