import ProximityPrize.SubmissionLower.Jet88Clean

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {F : Type*} [Field F]

theorem tightSlope {G H : Word F} {r s g v j z y u : ℕ} (p : Prime G) (nh : ¬ G ∣ H)
    (bG : G ∈ box F 1 (r+1) s) (h0 : H.weightedTotalDegree wz = j)
    (hg : H.weightedTotalDegree joint = g) (hv : H.weightedTotalDegree wu = v)
    (zn : 1+j ≤ z) (yn : r+1+g ≤ y) (un : s+v ≤ u) :
    Module.finrank F (chunk (cut G H) z y u) + size (z-1) (y-(r+1)) (u-s) +
      size (z-j) (y-g) (u-v) ≤ size z y u + size (z-1-j) (y-(r+1)-g) (u-s-v) := by
  have hn : H ≠ 0 := fun e => nh (by rw [e]; exact dvd_zero _)
  let A := box F (z-1) (y-(r+1)) (u-s)
  let B := box F (z-j) (y-g) (u-v)
  let C := box F (z-1-j) (y-(r+1)-g) (u-s-v)
  let W := box F z y u
  let π := (Ideal.Quotient.mkₐ F (cut G H)).toLinearMap.domRestrict W
  let f := (LinearMap.mulLeft F G).domRestrict A
  let h := (LinearMap.mulLeft F H).domRestrict B
  let m := (LinearMap.mulLeft F (G * H)).domRestrict C
  have fb : Function.Injective f := fun x y h => Subtype.ext (mul_left_cancel₀ p.ne_zero h)
  have hb : Function.Injective h := fun x y h => Subtype.ext (mul_left_cancel₀ hn h)
  have v1 : f.range ⊔ h.range ≤ π.ker.map W.subtype := by
    refine sup_le ?_ ?_
    · rintro _ ⟨q, rfl⟩
      have mG : G * (q : Word F) ∈ W := by
        have e := box_mul bG q.2
        rw [Nat.add_sub_cancel' (by omega : 1≤z), Nat.add_sub_cancel' (by omega : r+1≤y),
          Nat.add_sub_cancel' (by omega : s≤u)] at e
        exact e
      refine ⟨⟨G * q.val, mG⟩, ?_, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_left : Ideal.span {G} ≤ cut G H) (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    · rintro _ ⟨q, rfl⟩
      have mH : H * (q : Word F) ∈ W := by
        have bH : H ∈ box F j g v := mem_box.mpr ⟨h0.le,hg.le,hv.le⟩
        have e := box_mul bH q.2
        rw [Nat.add_sub_cancel' (by omega : j≤z), Nat.add_sub_cancel' (by omega : g≤y),
          Nat.add_sub_cancel' (by omega : v≤u)] at e
        exact e
      refine ⟨⟨H * q.val, mH⟩, ?_, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : Ideal.span {H} ≤ cut G H) (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
  have v2 : f.range ⊓ h.range ≤ m.range := by
    rintro _ ⟨⟨a,rfl⟩,⟨b,e⟩⟩
    change H * b.val = G * a.val at e
    obtain ⟨c, hc⟩ := (p.dvd_or_dvd (show G ∣ H * b.val from ⟨a.val,e⟩)).resolve_left nh
    have qa : a.val = H * c := by
      apply mul_left_cancel₀ p.ne_zero
      rw [← e,hc]; ring
    have inC : c ∈ C := by
      by_cases cz : c = 0
      · rw [cz]; exact C.zero_mem
      have b := mem_box.mp (show a.val ∈ box F (z-1) (y-(r+1)) (u-s) from a.2)
      rw [qa, weightedTotalDegree_mul wz H c hn cz, weightedTotalDegree_mul joint H c hn cz,
        weightedTotalDegree_mul wu H c hn cz, h0, hg, hv] at b
      exact mem_box.mpr ⟨by omega,by omega,by omega⟩
    refine ⟨⟨c,inC⟩, ?_⟩
    change G * H * c = G * a.val
    rw [qa,mul_assoc]
  have v3 := (Submodule.finrank_mono v1).trans (Submodule.finrank_map_le _ _)
  have v4 := (Submodule.finrank_mono v2).trans m.finrank_range_le
  have v5 := Submodule.finrank_sup_add_finrank_inf_eq f.range h.range
  rw [LinearMap.finrank_range_of_inj fb, LinearMap.finrank_range_of_inj hb] at v5
  have v6 : Module.finrank F (chunk (cut G H) z y u) + Module.finrank F π.ker = Module.finrank F W := by
    have e := π.finrank_range_add_finrank_ker
    unfold π at e
    rw [LinearMap.range_domRestrict] at e
    exact e
  unfold A B at v5
  unfold C at v4
  simp only [rk] at v4 v5
  change _ = Module.finrank F (box F z y u) at v6
  rw [rk] at v6
  omega


open Filter

/-- Rate for two equations with slope bounds 1 and j. -/
def rateSlope (r s g v j : ℕ) := 3*g*s^2+(6*r-1)*v*s+(3*r-2)*j*s^2

def refSlope (r s g v j : ℚ) : Polynomial ℚ :=
  let a := 3*g*s^2+(6*r-1)*v*s+(3*r-2)*j*s^2
  let b := -g*s^2+6*g*s+j^2*s^2+j*(-r*s^2-4*r*s*v+6*r*s+4*s^2+2*s*v-3*s)+
    2*r*s*v-2*r*v^2+6*r*v+7*s*v
  let c := 2*g+j^2*(-s^2/2-s*v+3*s/2)+
    j*(r*v^2-3*r*v+2*r-3*s^2/2-3*s*v+9*s/2)-r*v^2+3*r*v-2*v^2+6*v
  Polynomial.C (a/2) * Polynomial.X^2 + Polynomial.C (b/2) * Polynomial.X +
    Polynomial.C (c/2)
theorem bound_refSlope (r s g v j : ℚ) : (refSlope r s g v j).natDegree ≤ 2 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · apply Polynomial.natDegree_add_le_of_degree_le
    · exact Polynomial.natDegree_C_mul_X_pow_le _ _
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp
theorem value_refSlope (r s g v j : ℕ) (hr : 0 < r) :
    (Nat.factorial 2 : ℚ) * (refSlope r s g v j).coeff 2 = rateSlope r s g v j := by
  simp only [refSlope, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C, rateSlope, show Nat.factorial 2=2 from rfl]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ 6*r), Nat.cast_sub (by omega : 2 ≤ 3*r)]
  norm_num
  ring

theorem eval_refSlope (r s g v j N : ℕ) (np : 1+j ≤ N) (yn : N ≤ r*N) (un : s+v ≤ s*N) :
   (refSlope r s g v j).eval (N : ℚ) =
    (size N ((r*N+(r+1+g))) (s*N):ℚ) + size (N-1-j) ((r*N+(r+1+g))-(r+1)-g) (s*N-s-v) -
      size (N-1) ((r*N+(r+1+g))-(r+1)) (s*N-s) - size (N-j) ((r*N+(r+1+g))-g) (s*N-v) := by
  simp only [refSlope,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
     Polynomial.eval_X]
  rw [size_cast _ _ _ (by omega), size_cast _ _ _ (by omega),
    size_cast _ _ _ (by omega), size_cast _ _ _ (by omega)]
  rw [Nat.cast_sub (by omega : j ≤ N-1), Nat.cast_sub (by omega : j ≤ N),
    Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : g ≤ (r*N+(r+1+g))-(r+1)), Nat.cast_sub (by omega : v≤ s*N-s),
    Nat.cast_sub (by omega : r+1≤(r*N+(r+1+g))), Nat.cast_sub (by omega : s≤ s*N),
    Nat.cast_sub (by omega : g≤(r*N+(r+1+g))), Nat.cast_sub (by omega : v≤ s*N)]
  push_cast
  ring

variable {F : Type*} [Field F] {G H : Word F} {r s g v j : ℕ}
theorem incidenceSlope (p : Prime G) (nh : ¬ G ∣ H)
    (bG : G ∈ box F 1 (r+1) s) (h0 : H.weightedTotalDegree wz = j)
    (hg : H.weightedTotalDegree joint = g) (hv : H.weightedTotalDegree wu = v)
    (hr : 0 < r) (hs : 0 < s)
    (dim : (affineHilbertPolynomial ((cut G H).comap (pack F r s))).natDegree = 2) :
    affineDegree ((cut G H).comap (pack F r s)) ≤ (rateSlope r s g v j : ℚ) := by
  refine (affineDegree_le_of_eventually_affineHilbertFunction_le dim
    (bound_refSlope r s g v j) ?_).trans_eq (value_refSlope r s g v j hr)
  filter_upwards [eventually_ge_atTop (r+s+g+v+j+1)] with N hN
  have yn : N ≤ r*N := Nat.le_mul_of_pos_left N hr
  have un : s+v ≤ s*N := (by omega : s+v≤N).trans (Nat.le_mul_of_pos_left N hs)
  rw [eval_refSlope _ _ _ _ _ _ (by omega) yn un, le_sub_iff_add_le, le_sub_iff_add_le]
  have v1 := tightSlope p nh bG h0 hg hv (by omega : 1+j≤N) (show r+1+g ≤ (r*N+(r+1+g)) by omega) un
  have v2 := hf_le (cut G H) r s N g
  exact_mod_cast (by omega : affineHilbertFunction ((cut G H).comap (pack F r s)) N +
      size (N-j) ((r*N+(r+1+g))-g) (s*N-v) + size (N-1) ((r*N+(r+1+g))-(r+1)) (s*N-s) ≤
      size N ((r*N+(r+1+g))) (s*N) + size (N-1-j) ((r*N+(r+1+g))-(r+1)-g) (s*N-s-v))

theorem chargesSlope (p : Prime G) (nh : ¬ G ∣ H) (hr : 0 < r) (hs : 0 < s)
    (bG : G ∈ box F 1 (r+1) s) (bH : H ∈ box F j g v) :
    (∑ Q ∈ ((cut G H).comap (pack F r s)).minimalPrimesFinset, affineDegree Q) ≤
      (rateSlope r s g v j : ℚ) := by
  rcases ((cut G H).comap (pack F r s)).minimalPrimesFinset.eq_empty_or_nonempty with e|⟨q,hq⟩
  · rw [e,Finset.sum_empty]; exact Nat.cast_nonneg _
  have hv := (clean p nh hr hs q hq).2
  refine (sum_affineDegree_minimalPrimes_le fun Q hQ => (clean p nh hr hs Q hQ).1.trans hv.symm).trans ?_
  obtain ⟨h0,h1,h2⟩ := mem_box.mp bH
  refine (incidenceSlope p nh bG rfl rfl rfl hr hs hv).trans ?_
  rw [Nat.cast_le]
  unfold rateSlope
  gcongr

end Research6969.Jet88
