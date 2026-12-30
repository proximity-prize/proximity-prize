import ProximityPrize.SubmissionLower.North055

set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.DivisorBox

open MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {F : R} {g : Decoders} {w₀ : K}

/-- At jet index one, project the coefficients to the base field. If the
projection is a multiple of the original equation, differentiate along the
physical jets. Its second jet coefficient then certifies nondivisibility. -/
theorem prolong (hy : wt (idxF slots) F = 1) :
    ∃ V : R, ¬ F ∣ V ∧ wt (jetF slots) V ≤ wt (jetF slots) F ∧
      wt (idxF slots) V ≤ 2 ∧
      (∀ j : Fin 2, wt (seedF slots j) V ≤ wt (seedF slots j) F) ∧
      (∀ z : K, MvPolynomial.aeval (point g w₀ z) F = 0 →
        MvPolynomial.aeval (point g w₀ z) V = 0) := by
  have hw : degreeOf 2 F = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro m hm
    have h : m 1 + 2*m 2 ≤ 1 := (Finset.le_sup (f:=idxF slots) hm).trans hy.le
    omega
  have h₁ : planeY F = 1 := by
    have he : wt (idxF slots) F = planeY F := by
      apply le_antisymm
      · apply Finset.sup_le
        intro m hm
        change m 1 + 2*m 2 ≤ degreeOf 1 F
        rw [Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp hw.le m hm)]
        exact degreeOf_le_iff.mp le_rfl m hm
      · apply degreeOf_le_iff.mpr
        intro m hm
        exact (Nat.le_add_right (m 1) (2*m 2)).trans (Finset.le_sup (f:=idxF slots) hm)
    exact he.symm.trans hy
  have hf : F ≠ 0 := by
    intro hz
    rw [hz] at h₁
    simp [planeY] at h₁
  obtain ⟨H,l⟩ := Flow.choose_lift hf
  have hs : Ruling.Bound H (wt (jetF slots) F) 1 (fun j => wt (seedF slots j) F) := by
    apply Ruling.bound_raw.mpr
    apply (box_mem slots).mpr
    have hi : wt (idxF slots) (includeRaw H) ≤ wt (idxF slots) F := Finset.sup_mono l.small
    exact ⟨Finset.sup_mono l.small,hi.trans hy.le,fun _ => Finset.sup_mono l.small⟩
  by_cases hd : F ∣ includeRaw H
  · obtain ⟨_,hn⟩ := l.regular (by omega) (by rw [h₁];decide) hw hd
    have hfree := (l.fits hw).free
    have hk := (box_mem slots).mp (Ruling.bound_raw.mp hs.move)
    refine ⟨includeRaw (Flow.move H),?_,hk.1,hk.2.1,hk.2.2,?_⟩
    · rintro ⟨Q,hQ⟩
      apply hn
      have hz : pderiv 2 F = 0 := pderiv_eq_zero_of_notMem_vars
        (fun h => mem_vars_iff_degreeOf_ne_zero.mp h hw)
      have he : pderiv 2 (includeRaw (Flow.move H)) = includeRaw (Flow.slope H) := by
        rw [includeRaw,pderiv_map,Ruling.active_slope hfree]
      rw [←he,hQ]
      simp only [Derivation.leibniz,smul_eq_mul,hz,mul_zero,add_zero,zero_add]
      exact dvd_mul_right _ _
    intro z hz
    rw [raw_eval,move_eval _ _ _ _ hfree,l.zeros g w₀ z hz,dX_zero,map_zero]
  have hk := (box_mem slots).mp (Ruling.bound_raw.mp hs)
  refine ⟨includeRaw H,hd,hk.1,hk.2.1.trans (by decide),hk.2.2,?_⟩
  intro z hz
  rw [raw_eval,l.zeros g w₀ z hz,map_zero]

end Iris71.Geo.DivisorBox
end
end



set_option autoImplicit false
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.DivisorBox
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset
open MvPolynomial (aeval)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {F Q V H : R} {i j l G C : ℕ} {t : ℚ} {x : Fin 5 → Ω}
variable {N : Net Ω (Fin 5)} {A : Fin 2 → ℕ}

def Presented (N : Net Ω (Fin 5)) (C : ℕ) : Prop :=
  ∃ (g : Decoders) (w : K) (Γ : Finset K) (G : ℕ) (A : Fin 2 → ℕ), 2*C ≤ G ∧
    ∀ (i : ℕ) (f : R), f ∈ N.V i ↔ f ∈ boxSpace slots Ω 88021 28892 A ∧
      ∀ x ∈ marks5 g w Γ, WOrd (loadWeights G C) x f i

private theorem first_factor (hy : wt (idxF slots) H = 1) :
    ∃ F : R, F ∣ H ∧ Prime F ∧ wt (idxF slots) F = 1 := by
  induction H using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp [wt] at hy
  | h₂ c hc =>
    obtain ⟨q,hq,rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hc
    have hu := hq.ne_zero
    simp [wt,MvPolynomial.support_C,hu,idxF] at hy
  | h₃ f q hf hq ih =>
    have he : wt (idxF slots) q + wt (idxF slots) f = 1 :=
      (sup_weight_mul_field _ (idxF_add slots) hq.ne_zero hf).symm.trans hy
    by_cases h : wt (idxF slots) q = 1
    · exact ⟨q,dvd_mul_right ..,hq,h⟩
    obtain ⟨F,hd,hF,hf⟩ := ih (by omega)
    exact ⟨F,hd.trans (dvd_mul_left ..),hF,hf⟩

private theorem size_swap {u : (Fin 5 →₀ ℕ) → ℕ}
    (hu : ∀ a b, u (a+b) = u a + u b) (hl : l ≤ j)
    (hf : F ≠ 0) (hq : Q ≠ 0) (hv : V ≠ 0) (hd : wt u V ≤ 2 * wt u F) :
    wt u (F^(j-l) * (Q*V^l)) ≤ wt u (F^(j+l)*Q) := by
  have mul {f g : R} (h : f ≠ 0) (h' : g ≠ 0) :
      wt u (f*g) = wt u f + wt u g := sup_weight_mul_field _ hu h h'
  rw [mul (pow_ne_zero _ hf) (mul_ne_zero hq (pow_ne_zero _ hv)),
    mul hq (pow_ne_zero _ hv),mul (pow_ne_zero _ hf) hq,
    wt_pow hu hf,wt_pow hu hv,wt_pow hu hf,Nat.add_mul,Nat.sub_mul]
  have hd' := Nat.mul_le_mul_left l hd
  rw [show l * (2 * wt u F) = 2 * (l * wt u F) by ring] at hd'
  have := Nat.mul_le_mul_right (wt u F) hl
  omega

private theorem box_swap (hl : l ≤ j)
    (hf : F ≠ 0) (hq : Q ≠ 0) (hv : V ≠ 0) (hy : wt (idxF slots) F = 1)
    (h₀ : wt (jetF slots) V ≤ wt (jetF slots) F)
    (h₁ : wt (idxF slots) V ≤ 2)
    (h₂ : ∀ i, wt (seedF slots i) V ≤ wt (seedF slots i) F)
    (hs : F^(j+l)*Q ∈ boxSpace slots Ω 88021 28892 A) :
    F^(j-l) * (Q*V^l) ∈ boxSpace slots Ω 88021 28892 A := by
  obtain ⟨a,b,c⟩ := (box_mem slots).mp hs
  exact (box_mem slots).mpr
    ⟨(size_swap (jetF_add slots) hl hf hq hv (by omega)).trans a,
     (size_swap (idxF_add slots) hl hf hq hv (by omega)).trans b,
     fun i => (size_swap (seedF_add slots i) hl hf hq hv
       (by have := h₂ i;omega)).trans (c i)⟩

private def order (w : Fin 5 → ℕ) (x : Fin 5 → Ω) (F : R) := lowest w (around x F)

private theorem order_mul (w : Fin 5 → ℕ) (x : Fin 5 → Ω)
    (hf : F ≠ 0) (hq : Q ≠ 0) : order w x (F*Q) = order w x F + order w x Q := by
  unfold order
  rw [map_mul]
  exact lowest_mul _ ((map_ne_zero_iff _ (around_injective x)).mpr hf)
    ((map_ne_zero_iff _ (around_injective x)).mpr hq)

private theorem order_pow (w : Fin 5 → ℕ) (x : Fin 5 → Ω)
    (hf : F ≠ 0) (n : ℕ) : order w x (F^n) = n * order w x F := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.zero_mul]
    have hs := order_mul w x (one_ne_zero : (1:R) ≠ 0) one_ne_zero
    rw [one_mul] at hs
    omega
  | succ n ih =>
    rw [pow_succ,order_mul w x (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]

private theorem weight_gap (hg : 2*C ≤ G) (d : Fin 5 →₀ ℕ) :
    d = 0 ∨ Finsupp.weight (loadWeights G C) d = C ∨
      2*C ≤ Finsupp.weight (loadWeights G C) d := by
  rw [weight_formula]
  rcases Nat.eq_zero_or_pos (headSize d) with h|h
  · rw [h,mul_zero,zero_add]
    rcases Nat.eq_zero_or_pos (tailSize d) with u|u
    · left
      unfold headSize at h
      unfold tailSize at u
      ext k
      fin_cases k <;> simp <;> omega
    by_cases h₁ : tailSize d = 1
    · exact Or.inr (Or.inl (by rw [h₁,mul_one]))
    exact Or.inr (Or.inr (by rw [mul_comm 2];exact Nat.mul_le_mul_left _ (by omega)))
  exact Or.inr (Or.inr (hg.trans ((Nat.le_mul_of_pos_right _ h).trans (Nat.le_add_right _ _))))

private theorem order_gap (hg : 2*C ≤ G) (hf : F ≠ 0)
    (hp : 0 < order (loadWeights G C) x F) :
    order (loadWeights G C) x F = C ∨ 2*C ≤ order (loadWeights G C) x F := by
  have hn := (map_ne_zero_iff _ (around_injective x)).mpr hf
  obtain ⟨d,_,he⟩ := Finset.exists_mem_eq_inf'
    (MvPolynomial.support_nonempty.mpr hn) (Finsupp.weight (loadWeights G C))
  unfold order lowest at hp ⊢
  rw [dite_eq_left hn,he] at hp ⊢
  exact (weight_gap hg d).resolve_left (by rintro rfl;simp at hp)

private theorem order_adjacent (hg : 2*C ≤ G) (hf : F ≠ 0) (hv : V ≠ 0)
    (he : aeval x F = 0 → aeval x V = 0)
    (hp : 0 < order (loadWeights G C) x F) :
    C ≤ order (loadWeights G C) x V := by
  have h : WOrd (loadWeights G C) x F 1 := (WOrd.iff_lowest hf).mpr hp
  have hz := he (h.vanish (by decide))
  apply (WOrd.iff_lowest hv).mp
  intro d hd
  rcases weight_gap hg d with e|e|e
  · subst d
    exact False.elim ((MvPolynomial.mem_support_iff.mp hd) ((around_eval _ _).trans hz))
  · exact e.ge
  omega

private theorem order_swap (hl : l ≤ j) (hg : 2*C ≤ G)
    (hf : F ≠ 0) (hq : Q ≠ 0) (hv : V ≠ 0)
    (he : aeval x F = 0 → aeval x V = 0)
    (hs : WOrd (loadWeights G C) x (F^(j+l)*Q) i) :
    WOrd (loadWeights G C) x (F^(j-l) * (Q*V^l)) (min (i-l*C) ((j+(j-l))*C)) := by
  let w := loadWeights G C
  have h : i ≤ order w x (F^(j+l)*Q) :=
    (WOrd.iff_lowest (mul_ne_zero (pow_ne_zero _ hf) hq)).mp hs
  apply (WOrd.iff_lowest (mul_ne_zero (pow_ne_zero _ hf) (mul_ne_zero hq (pow_ne_zero _ hv)))).mpr
  change _ ≤ order w x (F^(j-l) * (Q*V^l))
  rw [order_mul _ _ (pow_ne_zero _ hf) hq,order_pow _ _ hf] at h
  rw [order_mul _ _ (pow_ne_zero _ hf) (mul_ne_zero hq (pow_ne_zero _ hv)),
    order_mul _ _ hq (pow_ne_zero _ hv),order_pow _ _ hf,order_pow _ _ hv]
  by_cases h₀ : order w x F = 0
  · rw [h₀,mul_zero] at h ⊢
    omega
  have hV : C ≤ order w x V := order_adjacent hg hf hv he (Nat.pos_of_ne_zero h₀)
  have hlV := Nat.mul_le_mul_left l hV
  have hlC := Nat.mul_le_mul_right C hl
  rcases order_gap (x:=x) hg hf (Nat.pos_of_ne_zero h₀) with e|e
  · change order w x F = C at e
    rw [e,Nat.add_mul] at h
    rw [e,Nat.sub_mul]
    omega
  have hlF : (j-l)*(2*C) ≤ (j-l)*order w x F := Nat.mul_le_mul_left _ e
  rw [show (j-l)*(2*C) = 2*((j-l)*C) by ring,Nat.sub_mul] at hlF
  rw [Nat.add_mul,Nat.sub_mul]
  omega

private theorem gate_swap (hl : l ≤ j) (ht : t < (j:ℚ)*C)
    (hi : t + (j:ℚ)*C < i) :
    t + ((j-l : ℕ):ℚ)*C < ↑(min (i-l*C) ((j+(j-l))*C) : ℕ) := by
  rw [Nat.cast_min]
  apply lt_min
  · have hc : (i:ℚ) - l*C ≤ ↑(i-l*C:ℕ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show i ≤ i-l*C+l*C by omega)
    rw [Nat.cast_sub hl]
    exact lt_of_lt_of_le (by linarith only [hi]) hc
  push_cast
  linarith only [ht]

private theorem Presented.step (pr : Presented N C) (hf : Force N t C H)
    (hp : Prime F) (hd : F ∣ H) (hy : wt (idxF slots) F = 1)
    (hl : l ≤ j) (ht : t < (j:ℚ)*C) (hi : i ≤ N.T) (hu : t + (j:ℚ)*C < i)
    (hq : F^(j+l)*Q ∈ N.V i) : F ∣ Q := by
  by_cases hn : Q = 0
  · rw [hn];exact dvd_zero _
  obtain ⟨g,w,Γ,G,A,hg,ha⟩ := pr
  obtain ⟨V,hv,h₀,h₁,h₂,he⟩ := prolong (g:=g) (w₀:=w) hy
  have hz : V ≠ 0 := fun h => hv (h.symm ▸ dvd_zero _)
  let d := min (i-l*C) ((j+(j-l))*C)
  have hle : d ≤ N.T := le_trans (min_le_left ..) ((Nat.sub_le _ _).trans hi)
  have hp' := (ha _ _).mp hq
  have hm : F^(j-l) * (Q*V^l) ∈ N.V d := by
    apply (ha _ _).mpr
    refine ⟨box_swap hl hp.ne_zero hn hz hy h₀ h₁ h₂ hp'.1,?_⟩
    rintro x ⟨v,hv',rfl⟩
    exact order_swap hl hg hp.ne_zero hn hz (he v) (hp'.2 _ ⟨v,hv',rfl⟩)
  have hd' := (pow_dvd_pow_of_dvd hd _).trans
    (hf.2 _ hle _ (gate_swap hl ht hu) _ hm)
  rw [pow_succ] at hd'
  have hdiv : F ∣ Q*V^l :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hd'
  exact (hp.dvd_or_dvd hdiv).resolve_right (fun h => hv (hp.dvd_of_dvd_pow h))

private theorem Presented.more (pr : Presented N C) (hf : Force N t C H)
    (hp : Prime F) (hd : F ∣ H) (hy : wt (idxF slots) F = 1)
    (ht : t < (j:ℚ)*C) (hi : i ≤ N.T) (hu : t + (j:ℚ)*C < i)
    {f : R} (hq : f ∈ N.V i) (r : ℕ) (hr : r ≤ j) :
    F^(j+r+1) ∣ f := by
  induction r with
  | zero => exact (pow_dvd_pow_of_dvd hd _).trans (hf.2 i hi j hu f hq)
  | succ r ih =>
    have hv : F^(j+(r+1)) ∣ f := by rw [← add_assoc];exact ih (by omega)
    obtain ⟨Q,rfl⟩ := hv
    have hb := pr.step hf hp hd hy hr ht hi hu hq
    rw [pow_succ]
    exact mul_dvd_mul_left _ hb

private theorem positive_jet (hy : wt (idxF slots) F = 1) :
    1 ≤ wt (jetF slots) F := by
  by_contra h
  have hz : wt (idxF slots) F ≤ 0 := by
    apply Finset.sup_le
    intro d hd
    have hu : jetF slots d ≤ 0 := (Finset.le_sup (f:=jetF slots) hd).trans (show wt (jetF slots) F ≤ 0 by omega)
    unfold jetF at hu
    unfold idxF
    omega
  omega

/-- When the index of the common divisor is one, an additional first-order
factor can be forced repeatedly above the second copy of the gate. -/
theorem Presented.boost (pr : Presented N C) (hf : Force N t C H)
    (hy : wt (idxF slots) H = 1) (hr : l ≤ j)
    (ht : 0 < l → t < (j:ℚ)*C) (hi : i ≤ N.T) (hu : t + (j:ℚ)*C < i) :
    ∃ W : R, W ≠ 0 ∧ (∀ f ∈ N.V i, W ∣ f) ∧
      (j+1)*wt (jetF slots) H + l ≤ wt (jetF slots) W ∧
      (j+1)*wt (idxF slots) H + l ≤ wt (idxF slots) W ∧
      ∀ a, (j+1)*wt (seedF slots a) H ≤ wt (seedF slots a) W := by
  obtain ⟨F,hd,hp,hy'⟩ := first_factor hy
  refine ⟨H^(j+1)*F^l,mul_ne_zero (pow_ne_zero _ hf.1) (pow_ne_zero _ hp.ne_zero),?_,?_,?_,?_⟩
  · intro f h
    have hdiv := hf.2 _ hi _ hu _ h
    rcases Nat.eq_zero_or_pos l with e|hpos
    · rw [e,pow_zero,mul_one]; exact hdiv
    have hm := pr.more hf hp hd hy' (ht hpos) hi hu h l hr
    obtain ⟨S,hS⟩ := hd
    have hs : S ≠ 0 := by rintro rfl;exact hf.1 (by rw [hS,mul_zero])
    have hrp : IsRelPrime F S := by
      apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
      rintro ⟨T,hT⟩
      have hT' : T ≠ 0 := by rintro rfl;exact hs (by rw [hT,mul_zero])
      have h₁ : wt (idxF slots) H = wt (idxF slots) F + wt (idxF slots) S := by
        rw [hS];exact sup_weight_mul_field _ (idxF_add slots) hp.ne_zero hs
      have h₂ : wt (idxF slots) S = wt (idxF slots) F + wt (idxF slots) T := by
        rw [hT];exact sup_weight_mul_field _ (idxF_add slots) hp.ne_zero hT'
      omega
    have hp' : F^(j+l+1)*S^(j+1) ∣ f :=
      (IsRelPrime.pow hrp).mul_dvd hm ((pow_dvd_pow_of_dvd (show S ∣ H by
        rw [hS];exact dvd_mul_left ..) _).trans hdiv)
    rw [hS,mul_pow,show F^(j+1)*S^(j+1)*F^l = F^(j+l+1)*S^(j+1) by
      rw [show j+l+1=j+1+l by omega,pow_add];ring]
    exact hp'
  · have hw : wt (jetF slots) (H^(j+1)*F^l) =
        wt (jetF slots) (H^(j+1)) + wt (jetF slots) (F^l) :=
      sup_weight_mul_field _ (jetF_add slots) (pow_ne_zero _ hf.1) (pow_ne_zero _ hp.ne_zero)
    rw [hw,wt_pow (jetF_add slots) hf.1,wt_pow (jetF_add slots) hp.ne_zero]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (positive_jet hy')) _
  · have hw : wt (idxF slots) (H^(j+1)*F^l) =
        wt (idxF slots) (H^(j+1)) + wt (idxF slots) (F^l) :=
      sup_weight_mul_field _ (idxF_add slots) (pow_ne_zero _ hf.1) (pow_ne_zero _ hp.ne_zero)
    rw [hw,wt_pow (idxF_add slots) hf.1,wt_pow (idxF_add slots) hp.ne_zero,hy',mul_one]
  · intro a
    have hw : wt (seedF slots a) (H^(j+1)*F^l) =
        wt (seedF slots a) (H^(j+1)) + wt (seedF slots a) (F^l) :=
      sup_weight_mul_field _ (seedF_add slots a) (pow_ne_zero _ hf.1) (pow_ne_zero _ hp.ne_zero)
    rw [hw,wt_pow (seedF_add slots a) hf.1]
    exact Nat.le_add_right _ _

end Iris71.Geo.DivisorBox
end
end
