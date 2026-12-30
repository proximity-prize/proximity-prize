import ProximityPrize.SubmissionLower.North052
import ProximityPrize.SubmissionLower.GateLane3
import ProximityPrize.SubmissionLower.SkyPackedRows
set_option Elab.async false
set_option linter.all false

section
section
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
end

section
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
end
end

section
section
namespace Iris71.Certificate.Corridor
set_option maxHeartbeats 24000000
set_option maxRecDepth 32000
def prefix4_0 (i : ℕ) : ℕ := (0x3447e4234d11ab068b44531dcad10e24d7b441bb9e7d0ff3b57343dc6c8fd0ee996834396fc1ed0dc931c3434c6de7d0c95d02b42fd6f81d0b51babb42aa7e2ad09fea44b4253f94ed089ddf1341fa2c7dd07307b1b419d554bd05b758b7413da711d043334bf40db4d61d02a4b0ab40766dc2d010c5873400f28eecff6aa6d33fa59bb9cfdc0086b3f39dfc8cfc0cde373ecc0c10cfa517f5f3e5c354acf88e3acb3dea6e41cf6c3583b3d76c81bcf4f119533d015291cf317ba5f3c8a1c1bcf13772ff3c113218cef5076af3b96a0f0ced62f54b3b1a742eceb6f1b633a9cb697ce97512a33a1d723fce7750217399cb09ace56f0e63391a7a8dce3635a0b3896d878ce15205a73811d246cdf3b2ff7378b6f73cdd1ef6233703b716cdafd73cb367aafebcd8d6c33335f0605acd6aafd573564ce7acd47a3a0734d8001dcd2448ffb3449facfcd00a14e333bac3ddccdcadd7f332a605cccb86fdb73298d529cc93e8893320626efcc6f1905f31725a28cc4a026ab30dd7322cc24a5c5330477600cbff041972fb066bfcbd91e6232f184937cbb2f590b2e7f211bcb8c8a8d72de4f1fecb65de3932d49bf53cb3ef16d32cad8c6fcb17c4faf2c105c8ccaf059adb2b7232cacac8b049f2ad3122ccaa0c98db2a32fda1ca78a631b2991f7ffca5046e8b28f00406ca27ac603284d2463c9fed740727a95bacc9d5c82cf2704ac66c9ac7c36b265ee04bc982dec3725b7c172c958ecf2b250f5266c92ea7653246595a3c9040eb8323ba8d97c8d92384f230e3c9ec8ade660f2260a509c88257de721b1c91ac856788cb2101ab06c82a48f6b20504cf3c7fdc9a531f9db0ffc7d0fb1d71ee9d938c7a3dde1f1e34c7a2c776727231d7e7e37c748b94b71cc6fee6c71ab2e7f1c0e4b93c6ec5fbf71b546617c6bdc046f1a995043c68ed4f1f19dd0bdfc65f9e30b191f9aa8c6301c71b1860fe53c6005021317a1388ec5d039a9716e04afcc59fd9723161e373bc56f2fe1f155afedec53e3d5cb1496a373c50d0244b13d1267fc4db7efab130a8982c4a9b3ddb1242cdf4c477a14ab1179f545c445479cf10b000e0c412a72e70fe4f229c3dfc05730f18ca7ec3ac936e70e4b8b37c37920c8f0d7d35a6c34568bab0cadcb18c3116b9630bdd4cd3c2dd29ac70b0bbc19c2a8a34cf0a391a26c273d8c6709656832c23eca65f0890a76ec2097877307bad906c1d3e344b06e3fe24c19e0b183060c17eac167f039f05332779c13192f1304592debc0faf3843037e2c56c0c41237f02a223ccc08cef50301c5155bc0558b0ff00e7020dc01de5b970007eae8bfe5ff8daff27d0eebfadd8cc6fe46b51dbf7571b4afd64986fbf3cca84efc817bdcbf03e37a6fb9cc037beca6b4e2fab654f8be90ade12f9ced4e8be56ab4baf8e64063be1c63a46f7fc97c3bde1d7016f711db61bda70578af6260b92bd6bef1eef53928a7bd3094082f44b32efbcf4f447ef35c2ab8bcb90ff12f26c104cbc7ce7166f17ae3f3bc4079c8ef088a5f1bc03c819aef95568abbc6d2196eea0f5febb8997d76edab848abb4c1962eecb50269bb0e56caaebbd6fd5bad0501c6eac4cd04ba9205656e9cb1a2bba5376b2ee8d0577cba14a410ee7d48527b9d58d8b6e6d7a35bb996332dae5d9b243b9569501ee4dab208b916b312ae3daa2d3b8d68d69ae2d984c8b896240fae1d7580cb855770dae0d41cc0b814866badfcfd304b7d352316deca7af4b791da656ddc414acb7501f0f2dcbca047b70e20346dbb41ddcb6cbdddaedaaa8d81b68958082d99fef4ab6468ec0ad894434ab60382092d7878991b5c031e52d679c22eb57c9e586d56aed2eb538c765ad45b0a9bb4f4ad0fad34a1a80b4b04f58ad2381ce4b46bae422d12511ceb426c9cdad010f941b3e1a1fbecefbd340b39c36cd6cde59fcdb35688422ccce5ee6b3109659ecbb6108ab2ca6113eca9cb4b5b283e86eec9824b61b23d2c69ac866d488b1f62d01ac74a5020b1aeea352c62cbe20b1676400ec50e1e7cb11f9a622c3ee7126b0d78d556c2cdb612b08f3cd6ac1abed2cb046a8e1ac0891665affdd171ebf6531a9afb4b6822be403ee2af6b580d2bd1a3dfbaf21b60d2bbf32edcaed7d07bebacb116bae8da7532b9a1e58eae433a8bab877ab29adf88a1eab74c621eadad96042b6200a4ead625e34ab4f2a399ad16e2a7ab3c42dddaccb23546b294a8f6ac7f2031eb16414c0ac32d9372b0327116abe64e5a2aeffbdceab997f90eadcbfac1ab4c6cd0eac9727c4aaff160faab6144acaab17b422aa2a514baa639c5c6a8f24d73aa1579532a7b938f5a9c71219ea67f139da97866a46a543dd3ca92976e5ea407959ca8da42d12a2ca3c88a88aca586a18bd1c9a83b0d6e2a04c5527a7eb0c03e9f0bc669a79ac60b69dca2554a74a3b75e9c8771ada6f96c33e9b43ab35a6a85835e99fed1aea656ff6c698b8e4d8a60561c6e9771e471a5b37f34a9629d036a56157a5294e0a7e3a50eeb06a93966b31a4bc3947e924b19dba4694257290feb399a416062228fb13820a3c28495e8e62a725a36ebd9fe8d13005ca31ab12ca8bc24377a2c65f28a8a707028a271c77fe891d861da21cea1e287c98506a1c7c6ef286746c8fa1725ddd6851e3c63a11caed3a83c6f42ca0c6b9bc6826e9393a0707e81a81151a40a019fd0d27fba87d89fc3354827e5edc009f6c271b67d02165c9f14d27027ba4368d9ebd372de7a453c339e65553d278e526ee9e0d2c8527783f65a9db4bced27621aa159d5c065c274be41b99d0308b8a7359bcdf9ca9c3e8e71f41b209c5037d26708d5c119bf6645ae6f257f499b9c496766dbc845a9b41e6dca6c526ad79ae73c9ee6ae732509a8c4a922697ada559a31109a2680d627399d58e9a2669eca389979c4752652f112e991db20da63be36de98c15745a624c3ad09864b3ff260d91c8b9807c81b65f64db9397aa937b65def776c974d15ffe5c78ef9796ef4f8925b01439596913ff6e598872e59632e728a580e7d0395d444fda5693616c95755954e55171f9a9516240c25399b70594b6a501a521b27239456dc12e509b6f6c93f6c91d24f1a8f5193966bfca4d9886459335c48e24c1553b992d4d2ad64a90f71a92739635a490b6fd792120f0264784bd5a91b03cede45fcdf0d914e1fd264473d45890ebb789e42e99ca3908903ee2415e3752902604d763fd1a3c68fc2ba1e63e43e1628f5f239b63cb4ef858efb4125a3b24cd8c8e971294a39937ad38e3297bee3800f6b58dcdd07b2366d408a8d68bc9ea34d857a78d035bfee33423b618c9dae70e31aaeb0b8c37b3c8e301265f58bd16bdb22e78ab708b6ad67ae2cddbac78b03f37b62b4193468a9cc2aee29a434358a3543e7628059cdc89cd76f6a2665cc7f89655bad224c4c26288fcf1dc223227dc6889439532217efde9882b31e161fda420887c1db5661e34495f8758358061c8d132686ee402d61ae49e948683fb2aa193aeadd86196644e178ff73385ae8148a15e3c2c685434c01a14364cc684d7c63b21287945c846befbf610d798b283ffc85860f2658ef83934fd020d73d438832685ef20bc009af82b96a7da0a0af874824bfd43608549fa581de3e07e069cfe5d81702c90e04e413b48101c8a4e0329dec280931208e016e5e99802408819ffb1924b7fb4abd2dfdf378e67f44fbbfdfc3411777ed4f80b9fa735b067e64a0781f8b1549c7df3f4c69f6edfd3b7d82f4b79f52953e47d11a00b5f36357987c9ff6811f19c07507c2df7d71efd362067bbba3cb5ee0966b07b48fa1b5ec3e14427ad5fa835ea7169ab7a62a4bede8a365d979eef888de6d407b6797af59b9e5034e2979069bb09e33138167891ea805e15dc45e781ce1c25df88f1de77a7812e1ddb2bf727731c879ddbdb2bf176bbb75adda02362e76454d855d827dcfa75ce8aad9d64c1f2275576e85dd46efb6f74dff8c09d29070a97468290edd0b07d9173efff209cecf20e673777aa55ccec596572fe9b4b5cb0825c4728560c01c92284b7720bcab01c73b74ef7191d8c69c552f51771178aae9c36903d8709ce0115c17d9fd67021d8979bf90c7b16fa673e89bda27a056f2ab1ab1bbb2b56a6eae91845b9c178736e3213189b7cec1b06db5360b5b5da8fab6d37f9fe9b3e4e0eb6cba5e939b1edb3f26c3c6369daff5073d6bbe08209adfad9456b3f4c551abff287d6ac02fa39aa01f3546a40b1a71a803383369c0d1f99a602f58169409033da401299c68bfebecda1fdd2e0683ee4bb19ff8efa267bd7a3319df27e33673babe819bea7cdc66b9796c199e0e9e46636e24fd97d5c38965b3e622595c9080565308471193bab58b64acbcc8591aaca4a64288eb2d8f99446963a3f9b9d8d86220a631efd6518b7161486299993a1895b00376213ccbd98742fce7618d977258529555e6106f8d95830e079e607ff072180f111a15ff87db9d7ed271585f70a02c57cb224af5ee85743d7a90298c5e5fa2789786c7dcb5dd68140976471f405d4cf30fd74200bb85cc2f759171f740fa5c388d8c96fccbcc25badb51856da07cc55b226d68d6b727eaf5a96b5e7d6942c0255a0a8dfd567113ec1597df50ed64ddf81458f0ea7f962a8e9a858636db09607210fb57d57e0055e396b8357471acb55bfef6ac56b8436ad59c2afd65628f73615784945a5599358155544a1835508fd9ed5302d49454784edd550bf2ac353e7288914e79a13c535589eb94c32351e52c3724b549e8e37d5230e0ebd479da962519dd50d9455083c8510a4ded943016f9d50764ac6140b069c34fe1cacdd3e5d6f0e4f4ccd3813c087c444eb75134539b18e1d4e2155ef53758a1444d8ada91534fdb2524cf3de3f532a0bdd54c5c601a53041c0474bc45f3f12de0b6154b2bdac712b7d9b9b4a92d1c6929186d2149f9434dd26b126e2495f2e6952447c50448c49220521dc439d48296d75d1f6e9ead478dbf6751cfed22346f186ee51a8cd9d84654c2fe51818b19245b77286515a255014519946f51329bfbe447b279d110aeed4d43dc2aed90e31d91a433c9d3890bb27e77429c7d4fd0930d8a041fbc9ff106ace2b6415a820b9042697c140b8a4331019df2aa40162f2d0ff12ee423f7321aa0fc85853a3ecf7a524f9f5b2253e2b37c6cf7636f773d8658a0cf4ceb7853ce0db70cf23784803c3abebf4ef9dd0783b94010b4ed0195573aeca0cb4ea62cce43a449c6bce7c170be399bf24f8e51d7a5b38f2a0cf4e276e3083848a6384dfcda3e7379e00cdcdd21b5ec36f2aec70da7311db3646ae4ecd7c1b04a3599fd844d50d899834ec9a78cd25695f2343e83308cf9ccd4d338fb5a1ccce0276332e02fb38ca209bb2322fef3d4c75e2178317ef2068c498afb330cd35c60c1d03d1a301ab8210bf04c01d2f6776a98bc362edd2eb36ede8b9647f302dfe9e2acb68fa6942d4901e34b3b79a322c9297468b0dc4ed52bdb5b7b8adfdb8e82b234b900ab1bcc6d2a6a64778a8367cfb29b0a3098a54dbdb728f604004a261814d283a83f709f71b9e7277e1f67c9c7e592a26c0d2a9c9987502a260299ef4968c8f6125437142c938e06a7248354850908ba52723c23f69c8d85595123002d74c8a7b10d0223d19f6c876cb87b21790009c845a3c4620b3da8c4814387301feda41e47e2883311f26571ac7b0919261e5ded93477e530b81d946149874bcb0431cc9aba88718f7cbd1bfdc5bd06e5d798e1b30a82d46b2688751a624b2f067ea89571992a67c864a95a1518c1b14906162d65917ef623185e16d752171baf2d45ac5337616468d7a8576dbe2e156ff1898541047781497cee2450ac9b7913be180744d4281fc12e2be51c49d1bdd61205b1c7c465a0c301126e0e9842db23a51046387343f54b32f0f63a310c3bc660d60e7f08ffc382fc8090d984f9843490777f0caf58b3030e7ee820bc401e2c2d3599560ad6236a42978cc6609e58ed2425b0bd9608f20cedc21dc7ac107fb5af801dfadb9a07012637c1a0a6bcf060305078160946e505006ae5811f4d79f03f891f840dc9566c02ea4a53c0980933c01d374b64050df13c00aea009c00000000 >>> (34*i)) % 17179869184
def b4_0 : Bin := ⟨0,6020,7291743,5260000,0,1,prefix4_0⟩
theorem pass4_0 : b4_0.finish 13706000 = true := by decide +kernel
theorem first4 : b4_0.first 13706000 6199157 = true := by decide +kernel
def lane4 : List Bin := []
theorem route4 : Route 13706000 b4_0 lane4 :=
  .last b4_0 pass4_0
end Iris71.Certificate.Corridor
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Physical.Revised
def limits : Fin 2 → ℕ := ![3119999,276799]
end Atlas71.Physical.Revised
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
abbrev tunedBase := paddedBox threeSlots (Generic 2) (rest orderBoth Atlas71.Physical.Revised.limits)
abbrev tunedLeft := paddedBox fourSlots (Generic 1) (rest orderS Atlas71.Physical.Revised.limits)
abbrev tunedRight := paddedBox fourSlots (Generic 1) (rest orderT Atlas71.Physical.Revised.limits)
theorem tuned_left : tunedLeft = liftSystem (Generic 1) (generic slotsS Ω) («Y» * T^276800) := by
  have he : «Y» * T^276800 = boxSpace slots Ω 88024 28896 ![0,276800] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignS.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem tuned_right : tunedRight = liftSystem (Generic 1) (generic slotsT Ω) («Y» * S^3120000) := by
  have he : «Y» * S^3120000 = boxSpace slots Ω 88024 28896 ![3120000,0] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignT.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem tuned_base : tunedBase = liftSystem (Generic 2) (generic slots Ω) «Y» := by
  rw [«Y»,alignBoth.box_eq]
  change boxSpace threeSlots (Generic 2) 88024 28896 _ = _
  congr 1;funext i;exact Fin.elim0 i
theorem tuned_degree (hp : Parent P axis) :
    deg (P.map (generic slots Ω)) tunedBase = 88024*degreeG P := by
  have hd := generic_dimension slots hp.prime (independent_slots hp.seeds)
  rw [hp.size,Fintype.card_fin] at hd
  have he : dim (P.map (generic slots Ω)) = 1 := by omega
  rw [deg,he,tuned_base,degreeG,mixed_seed hp.prime hp.size hp.seeds jet_good,
    List.replicate_succ,List.replicate_zero]
  ring
structure Projection where
  e : (Fin 4 ⊕ Fin 1) ≃ Fin 5
  o : (Fin 1 ⊕ Fin 1) ≃ Fin 2
  h : Aligned slots fourSlots e o
  u : System
  v : System
  m : ℕ
  pos : 0 < m
  lim : rest o Atlas71.Physical.Revised.limits 0 + 1 = m
  gu : Good u
  gv : Good v
  frame : paddedBox fourSlots (Generic 1) (rest o Atlas71.Physical.Revised.limits) =
    liftSystem (Generic 1) (generic e Ω) («Y» * v^m)
  ind : ∀ {J}, J.IsPrime → seedIdeal J = ⊥ → independent e J
  line : ∀ {J}, Line J → independent e J
  proj : ∀ {J L}, J.IsPrime → independent e J → ProperList L → dim J ≤ 1+L.length →
    mixed J (u::L) = mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω)))
  drop : ∀ {J}, J.IsPrime → dim J = 3 → seedIdeal J = ⊥ → mixed J [v,u,v] = 0
  both : ∀ {J}, dim J = 3 → mixed J [«Y»,u,v] = mixed J [«Y»,S,T]
  pair : ∀ {J}, dim J = 2 → mixed J [u,v] = mixed J [S,T]
def firstProjection : Projection where
  e := slotsS
  o := orderS
  h := alignS
  u := S
  v := T
  m := 276800
  pos := by decide
  lim := rfl
  gu := S_good
  gv := T_good
  frame := tuned_left
  ind := fun hp hi => independent_slotsS hp (seed_first hi)
  line := fun hp => independent_slotsS hp.prime hp.seed
  proj := pane_proj directions_slotsS
  drop := seeds_right
  both := fun _ => rfl
  pair := fun _ => rfl
def secondProjection : Projection where
  e := slotsT
  o := orderT
  h := alignT
  u := T
  v := S
  m := 3120000
  pos := by decide
  lim := rfl
  gu := T_good
  gv := S_good
  frame := tuned_right
  ind := fun hp hi => independent_slotsT hp (seed_other hi)
  line := fun hp => independent_slotsT hp.prime hp.other
  proj := pane_proj directions_slotsT
  drop := by
    intro J hp hd hi
    rw [mixed_perm (I:=J) ((repeat_pair T_good S_good).cons S_good) hd.le
      ((List.Perm.swap S T []).cons S),seeds_left hp hd hi]
  both := fun hd => mixed_perm ((repeat_pair T_good S_good).cons jet_good) hd.le
    ((List.Perm.swap S T []).cons «Y»)
  pair := fun hd => mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap S T [])

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
abbrev π := generic p.e Ω
abbrev image (P : Ideal R) := P.map p.π
abbrev D := paddedBox fourSlots (Generic 1) (rest p.o Atlas71.Physical.Revised.limits)
abbrev jet := liftSystem (Generic 1) p.π «Y»
def β : ℚ := p.m / 88024
def I (P : Ideal R) := mixed P [«Y»,«Y»,p.u] / 88024^2
def H (P : Ideal R) := degreeG P / 2 + p.I P / (4*p.β)
def surf (P : Ideal R) := mixed P [«Y»,p.u] / 88024
def count (P : Ideal R) := mixed P [p.u]
def W : ℕ := spaceMass 4 (rest p.o Atlas71.Physical.Revised.limits)
theorem β_pos : 0 < p.β := div_pos (Nat.cast_pos.mpr p.pos) (by norm_num)
theorem W_expr : (p.W:ℚ) = 4*p.β*Dual.V*88024^4 := by
  rw [W,spaceMass,Fin.prod_univ_one,p.lim,β,Dual.V]
  norm_num [Nat.factorial]
  ring
theorem dimension (hp : P.IsPrime) (hi : independent p.e P) :
    dim (p.image P) + 1 = dim P := by
  rw [generic_dimension p.e hp hi,Fintype.card_fin,Nat.add_comm]
theorem center (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).comap p.π = P := (generic_prime p.e hp hi).2
theorem prime (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).IsPrime := (generic_prime p.e hp hi).1
theorem degree_parent (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (p.I P + 2*p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 2 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf hf) hp.size.le
  rw [deg,he]
  simp only [D,p.frame,List.replicate_succ,List.replicate_zero]
  simp only [List.map_cons,List.map_nil] at hh
  rw [show p.image P = P.map (generic p.e Ω) from rfl,←hh,full_seed p.gu jet_good p.gv hp.size,
    p.drop hp.prime hp.size hp.seeds,p.both hp.size,degreeG,I,β]
  ring
theorem degree_H (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (4*p.β*p.H P) := by
  rw [p.degree_parent hp,H]
  have := p.β_pos
  field_simp
  ring
theorem cross_parent (hp : Parent P axis) :
    mixed (p.image P) [p.D,p.jet] = 88024^2 * (p.I P + p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf jet_good) hp.size.le
  simp only [List.map_cons,List.map_nil] at hh
  rw [D,p.frame]
  exact hh.symm.trans (by rw [cross_seed p.gu jet_good p.gv hp.size,p.both hp.size,degreeG,I,β];ring)
theorem degree_surf (hp : Surface P) :
    deg (p.image P) p.D = 88024 * (p.surf P + p.β*surfaceN P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (L:=[«Y» * p.v^p.m]) (by simpa [ProperList] using hf) hp.size.le
  rw [deg,he,D,p.frame,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [single_seed p.gu jet_good p.gv hp.size,p.pair hp.size,surf,surfaceN,β];ring)
theorem surf_jet (hp : Surface P) : deg (p.image P) p.jet = 88024*p.surf P := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hh := p.proj hp.prime hi (L:=[«Y»]) (by simpa [ProperList] using jet_good) hp.size.le
  rw [deg,he,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [mixed_perm (I:=P) (repeat_pair p.gu jet_good) hp.size.le
    (List.Perm.swap «Y» p.u []),surf];ring)
theorem degree_line (hp : Line P) : deg (p.image P) p.D = p.count P := by
  have hd := p.dimension hp.prime (p.line hp)
  rw [hp.size] at hd
  rw [deg,show dim (p.image P) = 0 by omega,List.replicate_zero]
  exact (p.proj hp.prime (p.line hp) (L:=[]) (by simp [ProperList]) hp.size.le).symm
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
theorem tuned_mass : (spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits):ℚ) = Dual.V * 88024^3 := by
  norm_num [spaceMass,Dual.V,Nat.factorial]
theorem tuned_jet (hs : ScaleEq G C E) (hp : Parent P axis) :
    multiplier axis E*degreeG P / (E*Dual.V) * (spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits):ℚ) /
      (Atlas71.Physical.factor C)^2 * normal2 axis G C = deg (P.map (generic slots Ω)) tunedBase := by
  rw [hs.norm,tuned_mass,tuned_degree hp,Dual.V]
  ring
namespace Projection
variable (p : Projection)
def surfQ (E : ℚ) (P : Ideal R) := (p.surf P + p.β*surfaceN P) / (4*p.β*Dual.V*E)
def lineQ (E : ℚ) (P : Ideal R) := p.count P / (4*p.β*Dual.V*E^2)
def actual (E : ℚ) (axis : Bool) (P : Ideal R) := multiplier axis E * p.H P
theorem actual_nn (he : 0 < E) (hp : Parent P axis) : 0 ≤ p.actual E axis P := by
  have hI : 0 ≤ p.I P := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good p.gu).cons jet_good) hp.size.le) (by norm_num)
  exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (degreeG_nn hp) (by norm_num))
    (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem surf_nn (hp : Surface P) : 0 ≤ p.surf P :=
  div_nonneg (mixed_nonneg (repeat_pair jet_good p.gu) hp.size.le) (by norm_num)
theorem surfQ_nn (he : 0 < E) (hp : Surface P) : 0 ≤ p.surfQ E P := by
  have hn : 0 ≤ surfaceN P := mixed_nonneg seeds_proper hp.size.le
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (add_nonneg (p.surf_nn hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem lineQ_nn (he : 0 < E) (hp : Line P) : 0 ≤ p.lineQ E P := by
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (mixed_nonneg (l:=[p.u]) (by simpa [ProperList] using p.gu) hp.size.le) (by positivity)
theorem weight_parent (hs : ScaleEq G C E) (hp : Parent P axis) :
    p.actual E axis P / (E*Dual.V) * p.W / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      deg (p.image P) p.D := by
  rw [actual,hs.norm,p.W_expr,p.degree_H hp,Dual.V]
  ring
theorem weight_surf (hs : ScaleEq G C E) (hp : Surface P) :
    p.surfQ E P * p.W / (Atlas71.Physical.factor C)^3 * (C*C*G:ℕ) = deg (p.image P) p.D := by
  rw [surfQ,p.W_expr,p.degree_surf hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
theorem weight_line (hs : ScaleEq G C E) (hp : Line P) :
    p.lineQ E P * p.W / (Atlas71.Physical.factor C)^4 * (C*C*G^2:ℕ) = deg (p.image P) p.D := by
  rw [lineQ,p.W_expr,p.degree_line hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection) {M : Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct : Restriction p.π := restricted p.e Ω
theorem child_ind (h : Child P k) : independent p.e P :=
  h.elim (fun hl => p.line hl.2) (fun hs => p.ind hs.2.prime hs.2.seeds)
theorem shift (hm : M.IsPrime) : dim (M.comap p.π) = dim M + 1 := by
  have h := project_dimension (fraction_model Ω (Fin 1)) (generic_right p.e Ω)
    (fun i => ⟨p.e (.inl i),generic_left p.e Ω i⟩) hm (parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin,Nat.add_comm] at h
  exact h
theorem compare (hp : P.IsPrime) (hi : independent p.e P) (hj : J.IsPrime)
    (hj' : independent p.e J) (h : p.image P ≤ p.image J) : P ≤ J := by
  have he := Ideal.comap_mono (f:=p.π) h
  rwa [p.center hp hi,p.center hj hj'] at he
theorem lift_strict (hp : P.IsPrime) (hi : independent p.e P) (h : M < p.image P) :
    M.comap p.π < P := by
  conv_rhs => rw [← p.center hp hi]
  exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he => h.not_ge (p.direct.eq_le he))
theorem height_eq (hp : P.IsPrime) (hi : independent p.e P) :
    height N p.π (unitC C) (p.image P) = age N C P := by
  rw [height,p.center hp hi]; rfl
theorem depth_parent (hp : Parent P axis) (ht : Early N C P z s x)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    parentFloor a z s (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.ind hp.prime hp.seeds) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have he : dim M = 3 := by omega
  rw [he]
  exact ht.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
theorem depth_child (hp : Child P k) (ht : Later N C P k z s b r)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    childFloor a z s r (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.child_ind hp) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have h₀ : 1 ≤ dim M := by omega
  interval_cases he : dim M
  · exact ht.2.2.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
def cost (E : ℚ) (P : Ideal R) (k : ℕ) := if k = 0 then p.lineQ E P else p.surfQ E P
def scaleChild (G C k : ℕ) := C*C*G^(2-k)
theorem parent_probe (q : Weigh N G C) (hp : Parent P axis) :
    ∃ Q : Probe N p.π (p.image P) 4 (normal2 axis G C), Accounts Q 1 := by
  have hi := p.ind hp.prime hp.seeds
  apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
  · rw [p.center hp.prime hi]; exact hp
  · rw [p.center hp.prime hi]; exact p.dimension hp.prime hi
theorem child_probe (q : Weigh N G C) (hp : Child P k) :
    ∃ Q : Probe N p.π (p.image P) 4 (scaleChild G C k), Accounts Q 1 := by
  have hi := p.child_ind hp
  have hc := p.center hp.prime hi
  have h := q.two p.direct (p.prime hp.prime hi) (by rw [hc];exact hp.light)
    (by rw [hc,hp.size];have := hp.small;omega)
    (r:=1) (by rw [hc];exact p.dimension hp.prime hi) (n:=4) rfl
  rw [hc,hp.size,show 3-(k+1) = 2-k by omega] at h
  exact h
theorem child_nonneg (hs : 0 < E) (hp : Child P k) : 0 ≤ p.cost E P k := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.lineQ_nn hs h
  · exact p.surfQ_nn hs h
theorem weight_child (hs : ScaleEq G C E) (hp : Child P k) :
    p.cost E P k * p.W / (unitC C)^(4-k) * scaleChild G C k = deg (p.image P) p.D := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.weight_line hs h
  · rw [scaleChild,show 2-1=1 by decide,pow_one]
    exact p.weight_surf hs h
theorem site_parent (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Parent P axis)
    (ht : Early N C P z s x) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) x (p.actual E axis P/(E*Dual.V)) 2
      (parentFloor a z s) := by
  have hi := p.ind hp.prime hp.seeds
  obtain ⟨Q,hQ⟩ := p.parent_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
    div_nonneg (p.actual_nn hs.large hp) (mul_pos hs.large Dual.V_pos).le,
    ⟨_,⟨Q⟩,(p.weight_parent hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_parent hp ht a⟩
theorem site_child (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Child P k)
    (ht : Later N C P k z s b r) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) (baseTime z b k) (p.cost E P k) k
      (childFloor a z s r) := by
  have hi := p.child_ind hp
  obtain ⟨Q,hQ⟩ := p.child_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.child_nonneg hs.large hp,
    ⟨_,⟨Q⟩,(p.weight_child hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_child hp ht a⟩
theorem parent_mass (q : Weigh N G C) (hp : Parent P axis) (hj : Child J k) (h : P ≤ J)
    {Q : Probe N p.π (p.image J) 4 l} (hq : Accounts Q 1) :
    (normal2 axis G C:ℚ) ≤ Q.T.mass 2 (p.image P) := by
  have hi := p.ind hp.prime hp.seeds
  have hc := p.center hp.prime hi
  have hd := Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
  change dim (p.image P) = 2 at hd
  have hr := hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
    (by rw [hc,hd,hp.size]) (by omega)
  rw [hc,hd] at hr
  exact hr _ (q.floor hp)
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
def baseProjection : Lens (Fin 3) (Fin 0) (Fin 2) where
  e := slots
  u := threeSlots
  lim := rest orderBoth Atlas71.Physical.Revised.limits
  n := 1
  card := Fintype.card_fin _
  add := by simp
  coeff := 1
  positive := zero_lt_one
  magnitude := intrinsic
  price := alignBoth.first_rate _
  rel := by intro F;rw [one_mul]
  dvd := intrinsic_dvd
  primary := fun hp => independent_slots hp.seeds
  bill := fun E axis P => multiplier axis E*degreeG P
  nn := fun he hp => mul_nonneg (mult_pos he _).le (degreeG_nn hp)
  degree := tuned_jet
def Projection.rate (p : Projection) (F : R) := 3/4 * intrinsic F +
  (wt (seedF slots (p.o (.inl 0))) F:ℚ)*88024 / (4*((rest p.o Atlas71.Physical.Revised.limits 0:ℚ)+1))
def Projection.lens (p : Projection) : Lens (Fin 4) (Fin 1) (Fin 1) where
  e := p.e
  u := fourSlots
  lim := rest p.o Atlas71.Physical.Revised.limits
  n := 2
  card := Fintype.card_fin _
  add := by simp
  coeff := 3/4
  positive := by norm_num
  magnitude := p.rate
  price := p.h.other_rate _
  rel := by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
  dvd := by
    intro F H hd hn
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (intrinsic_dvd hd hn) (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wt_divisor (seedF_add slots _) hd hn)) (by norm_num)
  primary := fun hp => p.ind hp.prime hp.seeds
  bill := p.actual
  nn := p.actual_nn
  degree := p.weight_parent

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def payment (E b r : ℚ) (P : Ideal R) (k : ℕ) := share b k r (p.cost E P k)
theorem pay_nn (hs : 0 < E) (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : Child P k) :
    0 ≤ p.payment E b r P k := by
  have := p.child_nonneg hs hp
  unfold payment share
  split <;> positivity
theorem coarse (q : Weigh N G C) (hs : ScaleEq G C E) (hz : 0 ≤ z) (hs' : 0 < s)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (f i))
    (ht : ∀ i ∈ U₀, Early N C (M i) z s (t i)) (hl : ∀ i ∈ U₀, z ≤ t i) :
    CoarseSource rows z s (E*Dual.V) U₀ (fun i => p.actual E (f i) (M i)) t := by
  refine hF.coarse (L:=fun i => p.image (M i)) hs' hz (mul_pos hs.large Dual.V_pos) ?_
    (fun i hi => p.site_parent q hs (hp i hi) (ht i hi)) hl
  intro i hi j hj h
  have h₁ := hp i hi
  have h₂ := hp j hj
  have h₃ := p.compare h₁.prime (p.ind h₁.prime h₁.seeds) h₂.prime (p.ind h₂.prime h₂.seeds) h
  exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size]))
theorem child_compare (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i)) :
    ∀ i ∈ U₀, ∀ j ∈ U₀, p.image (M i) ≤ p.image (M j) → i = j := by
  intro i hi j hj h
  exact hn i hi j hj (p.compare (hp i hi).prime (p.child_ind (hp i hi)) (hp j hj).prime
    (p.child_ind (hp j hj)) h)
end Projection

end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Dual (val)
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
structure WindowSurvey (N : Net Ω (Fin 5)) (G C : ℕ) (E : ℚ) {M : ℕ}
    (tab : Layers (val M)) : Prop where
  weights : Weigh N G C
  scale : ScaleEq G C E
  box : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits
  five : Focus N (AlgHom.id Ω R) slots Atlas71.Physical.Revised.limits (unitC C) 5 tab
  base : Focus N (generic slots Ω) threeSlots (rest orderBoth Atlas71.Physical.Revised.limits) (unitC C) 3 tab
  left : Focus N (generic slotsS Ω) fourSlots (rest orderS Atlas71.Physical.Revised.limits) (unitC C) 4 tab
  right : Focus N (generic slotsT Ω) fourSlots (rest orderT Atlas71.Physical.Revised.limits) (unitC C) 4 tab
  raw : ∀ i < tab.n, ∃ j : ℕ, (j:ℚ)/unitC C = tab.level i ∧
    tab.R i ≤ 6 * (finrank Ω (N.V j):ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1))
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance tunedCrossInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance tunedCrossInf2 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem tuned_transverse_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e) :
    4*ratio e 1 - 3*ratio d 1 = ((wt (seedF slots 1) f : ℚ)+1)/276800 := by
  obtain ⟨a,ha,ha',haj,hai,_⟩ := LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₃ := unit3 (E:=threeSlots) (rest orderBoth Atlas71.Physical.Revised.limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) hb
  have hd : d 0 = spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  rw [ha',haj,hai,← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  linarith only [ht₃,ht₄]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance tunedCrossInf3 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem tuned_transverse_count (hc : c ≠ 0) [Module.Finite Ω V]
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits) :
    finrank Ω (multiple c V) ≤ 3120000*(wt (seedF slots 1) f+1) *
      finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) := by
  have h := alignBoth.rank MonomialOrder.lex ht.2
  rw [rank_multiple_eq hc,lift_multiple,
    rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Fin.prod_univ_two]
  change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1) ≤ _
  have hs : wt (seedF slots 0) f ≤ 3119999 := ((box_mem slots).mp (hv hf)).2.2 0
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)

theorem tuned_transverse_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1)))
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e) :
    r ≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 2) (generic slots Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := tuned_transverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' := tuned_transverse_count hc hf ht hV
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
  have ht' : wt (seedF slots 1) f ≤ 276799 := ((box_mem slots).mp (hV hf)).2.2 1
  have hl : ((wt (seedF slots 1) f:ℚ)+1)/276800 ≤ 1 := by
    have : (wt (seedF slots 1) f:ℚ) ≤ 276799 := by exact_mod_cast ht'
    linarith
  change r ≤ min 1 (4*ratio e 1 - 3*ratio d 1)*ratio d 3
  rw [hw,min_eq_right hl]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  norm_num [Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor

theorem WindowSurvey.cross (ss : WindowSurvey N G C E tab) {i t j : ℕ} {d f : ℕ → ℕ}
    (hi : i < tab.n) (ht : (t:ℚ)/unitC C = tab.level i)
    (hj : (j:ℚ)/unitC C = tab.level i)
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (N.V j)) 4 (tab.R i) f) :
    tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨k,hk,hr⟩ := ss.raw i hi
  have hu (a b : ℕ) (he : (a:ℚ)/unitC C = b/unitC C) : a = b := by
    have h := congrArg (fun x : ℚ => x*unitC C) he
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j t (hj.trans ht.symm)
  have h₂ := hu k t (hk.trans ht.symm)
  subst j k
  exact tuned_transverse_rank (ss.box t) hr q u

theorem WindowSurvey.synchronized (ss : WindowSurvey N G C E tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
        (u : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.base.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.left.layer i hi hr
  have hh : j = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (hj.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  subst j
  exact ⟨t,d,f,ht,he,q,u,ss.cross hi he he q u⟩
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance tunedRevInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem tuned_reverse_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (q : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r d)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e) :
    ((wt (seedF slots 1) f : ℚ)+1)/276800 ≤ min 1 (1+4*ratio e 1-4*ratio d 1) := by
  obtain ⟨a,ha,ha',haj,hai,has⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₃ := unit4 (E:=fourSlots) (rest orderT Atlas71.Physical.Revised.limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) hb
  have hd : d 0 = spaceMass 4 (rest orderT Atlas71.Physical.Revised.limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  have hi' : orderT (.inl 0) = 0 := rfl
  have hl' : rest orderT Atlas71.Physical.Revised.limits 0 = 3119999 := rfl
  rw [ha',haj,hai,has 0,hi',hl',← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₃ ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  have h₀ : (wt (seedF slots 0) f:ℚ) ≤ 3119999 := by
    exact_mod_cast (show wt (seedF slots 0) f ≤ 3119999 from ((box_mem slots).mp (hv hf)).2.2 0)
  have h₁ : (wt (seedF slots 1) f:ℚ) ≤ 276799 := by
    exact_mod_cast (show wt (seedF slots 1) f ≤ 276799 from ((box_mem slots).mp (hv hf)).2.2 1)
  exact le_min (by linarith only [h₁]) (by linarith only [ht₃,ht₄,h₀])

theorem tuned_reverse_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1)))
    (q : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r d)
    (p : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e) :
    r ≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsT Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := tuned_reverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' : finrank Ω (multiple c V) ≤ (wt (seedF slots 1) f+1) *
      finrank (Generic 1) (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) := by
    rw [rank_multiple_eq hc,lift_multiple,
      rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsT Ω)).mpr hc)]
    have hh := alignT.rank MonomialOrder.lex ht.2
    rw [Fin.prod_univ_one] at hh
    exact hh
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignT.box_le hv)
  change r ≤ min 1 (1+4*ratio e 1 - 4*ratio d 1)*ratio d 4
  refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  have hl' : rest orderT Atlas71.Physical.Revised.limits 0 = 3119999 := rfl
  rw [Fin.prod_univ_one,hl']
  norm_num [Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor

theorem WindowSurvey.reverseSynchronized (ss : WindowSurvey N G C E tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) d)
        (u : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.right.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.left.layer i hi hr
  obtain ⟨k,hk,hm⟩ := ss.raw i hi
  have hu (a : ℕ) (he' : (a:ℚ)/unitC C = tab.level i) : a = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (he'.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j hj
  have h₂ := hu k hk
  subst j k
  exact ⟨t,d,f,ht,he,q,u,tuned_reverse_rank (ss.box t) hm q u⟩
end Iris71.Geo
end
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance otherInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance otherInf2 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem other_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
    (p : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e) :
    4*ratio e 1 - 3*ratio d 1 = ((wt (seedF slots 0) f : ℚ)+1)/3120000 := by
  obtain ⟨a,ha,ha',haj,hai,_⟩ := LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht p
  have ht₃ := unit3 (E:=threeSlots) (rest orderBoth Atlas71.Physical.Revised.limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderT Atlas71.Physical.Revised.limits) hb
  have hd : d 0 = spaceMass 3 (rest orderBoth Atlas71.Physical.Revised.limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderT Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderT (.inl 0) = 0 := rfl
  have hl : rest orderT Atlas71.Physical.Revised.limits 0 = 3119999 := rfl
  rw [ha',haj,hai,← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  linarith only [ht₃,ht₄]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance otherInf3 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem other_count (hc : c ≠ 0) [Module.Finite Ω V]
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits) :
    finrank Ω (multiple c V) ≤ 276800*(wt (seedF slots 0) f+1) *
      finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) := by
  have h := alignBoth.rank MonomialOrder.lex ht.2
  rw [rank_multiple_eq hc,lift_multiple,
    rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Fin.prod_univ_two]
  change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1) ≤ _
  rw [Nat.mul_comm (wt (seedF slots 0) f+1)]
  have hs : wt (seedF slots 1) f ≤ 276799 := ((box_mem slots).mp (hv hf)).2.2 1
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)

theorem other_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1)))
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
    (p : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e) :
    r ≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 2) (generic slots Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := other_width (d:=d) (e:=e) (r:=r) hc hpr hf ht
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' := other_count hc hf ht hV
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
  have ht' : wt (seedF slots 0) f ≤ 3119999 := ((box_mem slots).mp (hV hf)).2.2 0
  have hl : ((wt (seedF slots 0) f:ℚ)+1)/3120000 ≤ 1 := by
    have : (wt (seedF slots 0) f:ℚ) ≤ 3119999 := by exact_mod_cast ht'
    linarith
  change r ≤ min 1 (4*ratio e 1 - 3*ratio d 1)*ratio d 3
  rw [hw,min_eq_right hl]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  norm_num [Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor

theorem WindowSurvey.otherCross (ss : WindowSurvey N G C E tab) {i t j : ℕ} {d f : ℕ → ℕ}
    (hi : i < tab.n) (ht : (t:ℚ)/unitC C = tab.level i)
    (hj : (j:ℚ)/unitC C = tab.level i)
    (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
    (u : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (N.V j)) 4 (tab.R i) f) :
    tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨k,hk,hr⟩ := ss.raw i hi
  have hu (a b : ℕ) (he : (a:ℚ)/unitC C = b/unitC C) : a = b := by
    have h := congrArg (fun x : ℚ => x*unitC C) he
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j t (hj.trans ht.symm)
  have h₂ := hu k t (hk.trans ht.symm)
  subst j k
  exact other_rank (ss.box t) hr q u

theorem WindowSurvey.otherSynchronized (ss : WindowSurvey N G C E tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData threeSlots (rest orderBoth Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 2) (generic slots Ω) (N.V t)) 3 (tab.R i) d)
        (u : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.base.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.right.layer i hi hr
  have hh : j = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (hj.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  subst j
  exact ⟨t,d,f,ht,he,q,u,ss.otherCross hi he he q u⟩
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance oppositeInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem opposite_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (q : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r d)
    (p : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (multiple c V)) 4 r e) :
    ((wt (seedF slots 0) f : ℚ)+1)/3120000 ≤ min 1 (1+4*ratio e 1-4*ratio d 1) := by
  obtain ⟨a,ha,ha',haj,hai,has⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignT hc hpr hf ht p
  have ht₃ := unit4 (E:=fourSlots) (rest orderS Atlas71.Physical.Revised.limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderT Atlas71.Physical.Revised.limits) hb
  have hd : d 0 = spaceMass 4 (rest orderS Atlas71.Physical.Revised.limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderT Atlas71.Physical.Revised.limits) := p.volume
  have hi : orderT (.inl 0) = 0 := rfl
  have hl : rest orderT Atlas71.Physical.Revised.limits 0 = 3119999 := rfl
  have hi' : orderS (.inl 0) = 1 := rfl
  have hl' : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  rw [ha',haj,hai,has 0,hi',hl',← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₃ ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  have h₀ : (wt (seedF slots 1) f:ℚ) ≤ 276799 := by
    exact_mod_cast (show wt (seedF slots 1) f ≤ 276799 from ((box_mem slots).mp (hv hf)).2.2 1)
  have h₁ : (wt (seedF slots 0) f:ℚ) ≤ 3119999 := by
    exact_mod_cast (show wt (seedF slots 0) f ≤ 3119999 from ((box_mem slots).mp (hv hf)).2.2 0)
  exact le_min (by linarith only [h₁]) (by linarith only [ht₃,ht₄,h₀])

theorem opposite_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((Atlas71.Physical.Revised.limits u:ℚ)+1)))
    (q : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r d)
    (p : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
      (liftSystem (Generic 1) (generic slotsT Ω) U) 4 r e) :
    r ≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 1) (generic slotsS Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 Atlas71.Physical.Revised.limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 Atlas71.Physical.Revised.limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := opposite_width (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' : finrank Ω (multiple c V) ≤ (wt (seedF slots 0) f+1) *
      finrank (Generic 1) (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) := by
    rw [rank_multiple_eq hc,lift_multiple,
      rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slotsS Ω)).mpr hc)]
    have hh := alignS.rank MonomialOrder.lex ht.2
    rw [Fin.prod_univ_one] at hh
    exact hh
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignS.box_le hv)
  change r ≤ min 1 (1+4*ratio e 1 - 4*ratio d 1)*ratio d 4
  refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  have hl' : rest orderS Atlas71.Physical.Revised.limits 0 = 276799 := rfl
  rw [Fin.prod_univ_one,hl']
  norm_num [Fin.prod_univ_two,Atlas71.Physical.Revised.limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor

theorem WindowSurvey.oppositeSynchronized (ss : WindowSurvey N G C E tab) {i : ℕ}
    (hi : i < tab.n) (hr : 0 < tab.R i) :
    ∃ (t : ℕ) (d f : ℕ → ℕ), t ≤ N.T ∧ (t:ℚ)/unitC C = tab.level i ∧
      ∃ (q : LayerData fourSlots (rest orderS Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsS Ω) (N.V t)) 4 (tab.R i) d)
        (u : LayerData fourSlots (rest orderT Atlas71.Physical.Revised.limits)
        (liftSystem (Generic 1) (generic slotsT Ω) (N.V t)) 4 (tab.R i) f),
        tab.R i ≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄ := by
  obtain ⟨t,d,ht,he,q⟩ := ss.left.layer i hi hr
  obtain ⟨j,f,_,hj,u⟩ := ss.right.layer i hi hr
  obtain ⟨k,hk,hm⟩ := ss.raw i hi
  have hu (a : ℕ) (he' : (a:ℚ)/unitC C = tab.level i) : a = t := by
    have h := congrArg (fun x : ℚ => x*unitC C) (he'.trans he.symm)
    simp only [div_mul_cancel₀ _ ss.scale.fac.ne'] at h
    exact_mod_cast h
  have h₁ := hu j hj
  have h₂ := hu k hk
  subst j k
  exact ⟨t,d,f,ht,he,q,u,opposite_rank (ss.box t) hm q u⟩
end Iris71.Geo
end

namespace Iris71
namespace Motion
open Finset
structure Together (F : Motion) (mode : ℕ) {m : ℚ}
    (L : Layers m) {ι : Type} (I : Finset ι) (w t n : ι → ℚ) (z s c b Q : ℚ) : Prop where
  nonneg : ∀ i ∈ I, 0 ≤ w i
  time : ∀ i ∈ I, 0 ≤ t i
  price : ∀ i ∈ I, F.f*w i ≤ n i
  layer : ∀ J ⊆ I, 0 < (∑ i ∈ J, w i) → ∀ i < L.n, 0 < L.R i →
    ∃ (P : Residual4 (L.R i)) (U : Residual3 (L.R i)),
      (z < L.level i → P.atClock (L.level i-z) s c b Q) ∧
      Alignment P mode U ∧
      F.FixedLayer ℕ J w t n (L.R i) (L.level i) U.r₁ U.r₂

theorem Together.source {F : Motion} {mode : ℕ} {m z s c b Q : ℚ} {L : Layers m}
    {ι : Type} {I : Finset ι} {w t n : ι → ℚ} (a : F.Together mode L I w t n z s c b Q) :
    F.Source ℕ L I w t n := by
  refine ⟨a.nonneg,a.time,a.price,?_⟩
  intro J hJ hp i hi hR
  obtain ⟨_,_,_,_,h⟩ := a.layer J hJ hp i hi hR
  exact h.layer

lemma Alignment.same {R : ℚ} (p : Residual4 R) : Alignment p 5 p.toResidual3 := by
  apply Alignment.right
  simp only [add_sub_cancel_right,min_self,one_mul]
  exact p.rank₄

end Motion
end Iris71

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Dual (val)
open Iris71.Certificate (Parameters)
variable {G C : ℕ} {N : Net Ω (Fin 5)} {E : ℚ}
variable {M : ℕ} {tab : Layers (val M)}
local notation "unitC" => Atlas71.Physical.factor
local instance bothInf : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

def Projection.AtClock (p : Projection) (N : Net Ω (Fin 5)) (C : ℕ) {μ : ℚ} (rows : Layers μ)
    (z s c b Q : ℚ) : Prop :=
  ∀ i < rows.n, 0 < rows.R i → ∀ (j : ℕ) (d : ℕ → ℕ), j ≤ N.T →
    (j:ℚ)/unitC C = rows.level i →
    ∀ hd : LayerData fourSlots (rest p.o Atlas71.Physical.Revised.limits) (liftSystem (Generic 1) p.π (N.V j)) 4 (rows.R i) d,
      z < rows.level i → hd.four.atClock (rows.level i - z) s c b Q

def EitherPane (N : Net Ω (Fin 5)) (C : ℕ) {μ : ℚ} (rows : Layers μ) (z s c b Q : ℚ) : Prop :=
  firstProjection.AtClock N C rows z s c b Q ∨ secondProjection.AtClock N C rows z s c b Q

variable {z s c b Q : ℚ} {κ : Type} {I : Finset κ} {w t n : κ → ℚ} {F : Motion}

theorem WindowSurvey.alignBase (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : baseProjection.FixedSource N C F tab I w t n) :
    F.Together 3 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.synchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.otherSynchronized hi hR
    exact ⟨u.four,q.three,hp i hi hR j f hj he u,.base q.three hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

theorem WindowSurvey.alignLeft (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : firstProjection.lens.FixedSource N C F tab I w t n) :
    F.Together 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,hj,he,u⟩ := ss.left.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.oppositeSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩

theorem WindowSurvey.alignRight (ss : WindowSurvey N G C E tab)
    (hp : EitherPane N C tab z s c b Q)
    (h : secondProjection.lens.FixedSource N C F tab I w t n) :
    F.Together 5 tab I w t n z s c b Q := by
  refine ⟨h.nonneg,h.time,h.price,?_⟩
  intro J hJ hpos i hi hR
  rcases hp with hp | hp
  · obtain ⟨j,d,f,hj,he,q,u,hc⟩ := ss.reverseSynchronized hi hR
    exact ⟨u.four,q.four.toResidual3,hp i hi hR j f hj he u,.right q.four hc,
      h.layer J hJ hpos i hi hR j d hj he q⟩
  · obtain ⟨j,d,hj,he,u⟩ := ss.right.layer i hi hR
    exact ⟨u.four,u.four.toResidual3,hp i hi hR j d hj he u,.same u.four,
      h.layer J hJ hpos i hi hR j d hj he u⟩

end Iris71.Geo
end

/- The stopping time of a child is a separate input from the divisor age.
   This lets a pressure window keep its stopping time when its gate moves. -/
namespace Iris71
variable {u s r b q δ : ℚ}
lemma charge_surface_clock (hu : 0 ≤ u) (hs : 0 < s) (hδ : 0 < δ) (hr : 0 ≤ r) (hrs : r ≤ δ)
    (hq : 0 ≤ q) :
    (r*q) * u * min u s * min u (δ) / δ ≤ q*u*min u s*min u r := by
  apply (div_le_iff₀ (hδ)).mpr
  have hd := le_min hu hs.le
  have h := mul_le_mul_of_nonneg_left (threshold_min hu (hδ) hr hrs)
    (show 0 ≤ q*u*min u s by positivity)
  linarith only [h]
lemma shift_charge_clock (hu : 0 ≤ u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ b) :
    u * min u s * min u (δ) / δ ≤
      (u+b) * min (u+b) (s+b) * min (u+b) (δ+b) / (δ+b) := by
  have hc := hδ
  have hd := le_min hu hs.le
  have hds := min_le_right u (δ)
  have hm : min u (δ)*(δ+b) ≤ (min u (δ)+b)*δ := by
    linarith only [mul_le_mul_of_nonneg_right hds hb]
  apply (div_le_div_iff₀ hc (by positivity : 0 < δ+b)).mpr
  rw [min_add_add_right,min_add_add_right]
  have he := le_min hu hc.le
  rw [mul_assoc, mul_assoc (a:=(u+b)*(min u s+b))]
  gcongr <;> linarith
lemma charge_curve_clock (hu : 0 ≤ u) (hs : 0 < s) (hδ : 0 < δ) (hr : 0 ≤ r) (hrs : r ≤ δ)
    (hb : 0 ≤ b) (hq : 0 ≤ q) :
    ((r+b)*b*q) * u * min u s * min u (δ) / δ ≤
      q*(u+b)*min (u+b) (s+b)*b*min (u+b) (r+b) := by
  have hc := hδ
  have h := mul_le_mul_of_nonneg_left (shift_charge_clock hu hs hδ hb)
    (show 0 ≤ (r+b)*b*q by positivity)
  have hh := mul_le_mul_of_nonneg_left
    (threshold_min (add_nonneg hu hb) (add_pos_of_pos_of_nonneg hc hb)
      (add_nonneg hr hb) (add_le_add_left hrs b))
    (show 0 ≤ q*(u+b)*min (u+b) (s+b)*b by positivity)
  rw [← mul_div_assoc, ← mul_div_assoc] at h
  apply le_trans (le_of_eq (by ring : _ = (r+b)*b*q * (u * min u s * min u (δ)) / δ))
  apply h.trans
  apply (div_le_iff₀ (by positivity : 0 < δ+b)).mpr
  linarith only [hh]
end Iris71

noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {a b s r z x u y q m δ : ℚ} {j l : ℕ} {d : ℕ → ℕ}
def childBandClock (u s b δ : ℚ) :=
  band u δ b
def endRunClock (u s b δ : ℚ) := run4 (band u s b) (band u s b * childBandClock u s b δ) (band u s b * childBandClock u s b δ * (b/(u+b)))
def endFeeClock (u s b δ : ℚ) := fee4 (band u s b) (band u s b * childBandClock u s b δ) (band u s b * childBandClock u s b δ * (b/(u+b))) u s
theorem childBandClock_pos (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ b) : 0 < childBandClock u s b δ :=
  band_pos hu hδ hb
theorem end_factorsClock (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ b) :
    Factors 4 (endRunClock u s b δ) (endFeeClock u s b δ) := by
  have := band_pos hu hs hb
  have hd := childBandClock_pos hu hs hδ hb
  exact run4_pos this.le (mul_pos this hd).le (by positivity) _ _
theorem child_shiftClock (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hx : z-b ≤ x) (hz : x ≤ z) (hl : l ≤ 1) (hr : r ≤ δ) :
    Balance 4 (z+u) x (childFloor (z+u) z s r) l (endRunClock u s b δ) (endFeeClock u s b δ) := by
  have hb : 0 ≤ b := by linarith
  have ha := band_pos hu hs hb
  have hd := childBandClock_pos hu hs hδ hb
  have hrc := hr
  refine ⟨by linarith,?_,fun _ hj _ hh => run4_post (by omega : l ≤ 2) le_rfl hj hh⟩
  intro j hj _
  interval_cases j
  · simp only [endRunClock,run4,childFloor,min_eq_right (show z ≤ z+u by linarith)]
    rw [mul_assoc (band u s b * childBandClock u s b δ) (b/(u+b))]
    exact mul_le_mul_of_nonneg_left (end_bound hu hx hz) (mul_pos ha hd).le
  · simp only [endRunClock,run4,childFloor,mul_assoc]
    exact mul_le_mul_of_nonneg_left (band_bound hu hrc hx hz) ha.le
  · simp only [endRunClock,run4,childFloor,one_mul]
    exact band_bound hu le_rfl hx hz
  simp [endRunClock,run4,childFloor]
variable {σ κ K : Type} [Fintype σ] [Fintype κ] [Field K]
variable {E : (Fin 3 ⊕ κ) ≃ σ} {A : κ → ℕ} {V : Submodule K (MvPolynomial σ K)}
variable {R : ℚ}
theorem LayerData.stream_terminalClock (p : LayerData E A V 4 R d) (hu : 0 < u) (hb : 0 ≤ b) (s : ℚ) (hδs : δ ≤ s) :
    stream (endFeeClock u s b δ) 4 (ratio d) =
    if u ≤ s then p.four.early (Iris71.Residual4.clockBand δ b u) (b/(u+b))
    else p.four.post ((s+b)/(u+b)) ((δ+b)/(u+b)) (b/(u+b)) := by
  rw [endFeeClock,stream_four,p.unit]
  simp only [Iris71.Residual4.early,Iris71.Residual4.post,LayerData.four,LayerData.three]
  split
  next hs =>
    have hm : min (u+b) (δ+b) = min u δ + b := by
      rcases le_total u δ with hl|hl
      · rw [min_eq_left (show u+b ≤ δ+b by linarith),min_eq_left hl]
      rw [min_eq_right (show δ+b ≤ u+b by linarith),min_eq_right hl]
    rw [show band u s b = 1 from clip_eq (show 0 < u+b by positivity) (by linarith only [hs])]
    simp only [Iris71.Residual4.clockBand,childBandClock,band,clip,hm]
    ring
  next hs =>
    have hcs := hδs
    simp only [childBandClock, band,clip,
      min_eq_right (by linarith only [hs] : s+b ≤ u+b),
      min_eq_right (by linarith only [hs,hcs] : δ+b ≤ u+b)]
    ring
end Atlas71.Multi
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {δ : ℚ}
theorem share_cost_clock (k : ℕ) (hk : k ≤ 1) («Z» : ℚ) (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ B₀)
    (hl : 0 ≤ x) (hr : x ≤ δ) (hq : 0 ≤ a) :
    share B₀ k x a * u * min u s * min u (δ) / δ ≤
      rise («Z»+u) (baseTime «Z» B₀ k) (childFloor («Z»+u) «Z» s x) a k 4 := by
  interval_cases k
  · simp only [share,baseTime,ite_true]
    rw [curve_rise hu]
    exact Iris71.charge_curve_clock hu.le hs hδ hl hr hb hq
  simp only [share,baseTime,one_ne_zero,ite_false,surface_rise]
  exact Iris71.charge_surface_clock hu.le hs hδ hl hr hq
theorem Clocked.child_bound_clock (hδs : δ ≤ s) (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
    (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i)) (q i) (k i)
      (childFloor («Z»+u) «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ δ) :
    (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) * u * min u s * min u (δ) / δ ≤ stream (endFeeClock u s B₀ δ) 4 (ratio d) := by
  have hz (i : ι) : «Z»-B₀ ≤ baseTime «Z» B₀ (k i) ∧ baseTime «Z» B₀ (k i) ≤ «Z» := by
    unfold baseTime;split <;> constructor <;> linarith
  have hh' := H.sum ht p he hn hh
    (by
      intro i hi j hj _
      apply (hz i).2.trans
      have := hl i hi
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by intro i _;exact le_rfl) (end_factorsClock hu hs hδ hb)
    (fun i hi => child_shiftClock hu hs hδ hδs (hz i).1 (hz i).2 (hk i hi) (hr i hi))
  apply le_trans _ hh'
  rw [div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
  exact sum_le_sum fun i hi => by
    rw [← div_eq_mul_inv]
    exact share_cost_clock _ (hk _ hi) «Z» hu hs hδ hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem Clocked.child_layer_clock (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
      (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ δ) :
    p.four.atClock (a-«Z») s δ B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.child_bound_clock (ℓ:=ℓ) (k:=k) (q:=q) hδs ht p.stage ha (sub_pos.mpr hu) hs hδ hb hn
    (by simpa only [add_sub_cancel] using hh) hk hl hr
  rw [p.stream_terminalClock (sub_pos.mpr hu) hb s hδs] at hh'
  exact hh'
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Projection
variable (p : Projection)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable {δ : ℚ}
theorem collect_clock (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 ≤ b)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b (t i))
    (hl : ∀ i ∈ U₀, 0 ≤ t i) (hr : ∀ i ∈ U₀, t i ≤ δ) :
    p.AtClock N C rows z s δ b (∑ i ∈ U₀, p.payment E b (t i) (M i) (d₀ i)) := by
  intro i hi hR j d hj he hd hu
  refine hF.clock.child_layer_clock (L:=fun i => p.image (M i))
    (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀) (ℓ:=t) hj hd he hu hs' hδ hδs hb
    (p.child_compare hn hp) ?_ (fun i hi => (hp i hi).small) hl hr
  intro i hi
  rw [hd.volume]
  exact p.site_child q hs (hp i hi) (ht i hi) _
end Projection
end Iris71.Geo
end
end

namespace Iris71.Certificate.Window
section
variable {x y r ρ x₀ y₀ m z a T k L g A B D : ℚ}

private theorem agm_pair (x y : ℚ) : 4 * x * y ≤ (x+y)^2 := by
  linarith only [sq_nonneg (x-y)]

private theorem agm_four {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    256*x*y*z^2 ≤ (x+y+2*z)^4 := by
  have h₁ := mul_le_mul_of_nonneg_right (agm_pair x y) (sq_nonneg (8*z))
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 4*(x+y)*(2*z) by positivity) (agm_pair (x+y) (2*z)) 2
  linarith only [h₁,h₂]

private theorem agm_five {x y z : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3125*x*y*z^3 ≤ (x+y+3*z)^5 := by
  have h₁ := mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
  have h₂ := mul_nonneg (sq_nonneg (x+y-2*z))
    (show 0 ≤ 4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
  linarith only [h₁,h₂]



lemma triangle (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (h : 3*x+y ≤ 4*g) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    A*x+B*y ≤ min (A+B) (min (4*g*B+max 0 (A-3*B)) ((4*g*A+max 0 (3*B-A))/3)) := by
  refine le_min ?_ (le_min ?_ ?_)
  · exact add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')
  · have hu := (mul_le_mul_of_nonneg_right (le_max_right 0 (A-3*B)) hx).trans
      (mul_le_of_le_one_right (le_max_left _ _) hx')
    linarith only [hu,mul_le_mul_of_nonneg_right h hb]
  · have hu := (mul_le_mul_of_nonneg_right (le_max_right 0 (3*B-A)) hy).trans
      (mul_le_of_le_one_right (le_max_left _ _) hy')
    linarith only [hu,mul_le_mul_of_nonneg_right h ha]

lemma square (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hg : g ≤ 1)
    (h : 4*x+y ≤ 1+4*g) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    A*x+B*y ≤ B + A*g + max 0 (A-4*B)*min (1-g) (1/4) := by
  rcases le_total x g with h₁|h₁
  · have hp : 0 ≤ min (1-g) (1/4) := le_min (by linarith) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left h₁ ha,mul_le_of_le_one_right hb hy',
      mul_nonneg (le_max_left 0 (A-4*B)) hp]
  · have hp : x-g ≤ min (1-g) (1/4) := le_min (by linarith) (by linarith)
    have hu := (mul_le_mul_of_nonneg_right (le_max_right 0 (A-4*B)) (sub_nonneg.mpr h₁)).trans
      (mul_le_mul_of_nonneg_left hp (le_max_left _ _))
    linarith only [hu,mul_le_mul_of_nonneg_right h hb]

lemma plane {d : ℕ} (hd : d=2 ∨ d=3) (hX : 0 < x₀) (hY : 0 < y₀)
    (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hh : m^d*x₀*y₀ ≤ x*y*z^d) :
    ((d:ℚ)+2)*m ≤ m*x/x₀ + m*y/y₀ + (d:ℚ)*z := by
  have hw : m^2*m^d ≤ (m*x/x₀)*(m*y/y₀)*z^d := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg m)]
  have ha : 0 ≤ m*x/x₀ := by positivity
  have hb : 0 ≤ m*y/y₀ := by positivity
  rcases hd with rfl|rfl
  · norm_num
    by_contra! h
    have ht := pow_lt_pow_left₀ h (by positivity) (by decide : (4:ℕ) ≠ 0)
    linarith only [ht,hw,agm_four ha hb hz]
  · norm_num
    by_contra! h
    have ht := pow_lt_pow_left₀ h (by positivity) (by decide : (5:ℕ) ≠ 0)
    linarith only [ht,hw,agm_five ha hb hz]

/-- A supporting plane for a motion layer, using either two or three copies
    of the second residual divided by the first. -/
lemma support {d : ℕ} (hd : d=2 ∨ d=3) (hX : 0 < x₀) (hY : 0 < y₀)
    (hm : 0 ≤ m) (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (ht : 0 < T) (hk : 0 < k)
    (hcost : (max 0 (L-a*(1-x)))^2 ≤ T^2*(x^2-r))
    (hρ : m^d*x₀*y₀ ≤ ρ) (hv : ρ ≤ x*y*(r/x)^d)
    (ha : (d:ℚ)*motionSlope a T k+T*m/x₀ ≤ 2*d*k*A)
    (hb : T*m/y₀ ≤ 2*d*k*B) :
    2*d*k*(L-a) + ((d:ℚ)+2)*T*m ≤ 2*d*k*(A*x+B*y) := by
  have hh := plane hd hX hY hm hx.le hy (div_nonneg hr hx.le) (hρ.trans hv)
  have hh' := mul_le_mul_of_nonneg_left hh ht.le
  rw [mul_add,mul_add,show T*(m*x/x₀)=T*m/x₀*x by ring,
      show T*(m*y/y₀)=T*m/y₀*y by ring] at hh'
  have h₀ := motion_tangent ht hk.le hx hcost
  linarith only [hh',mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) d),
    mul_le_mul_of_nonneg_right ha hx.le,mul_le_mul_of_nonneg_right hb hy]

end
end Iris71.Certificate.Window

namespace Iris71.Certificate.Window

/-- The old lower witness may stop working as the cutoff increases.
    The high-end charge must be tested at the cutoff used for selection. -/
structure Choice (n : ℕ) (W : ℕ → ℚ → Prop) (priced : ℕ → Prop)
    (q : ℕ → ℚ) (j g : ℕ) : Prop where
  inside : j < n
  adjacent : g = j ∨ g = j+1
  old : W j (q j)
  good : priced g
  ruled : ¬W g (q (j+1))

theorem choose {n : ℕ} {W : ℕ → ℚ → Prop} {priced : ℕ → Prop} {q : ℕ → ℚ}
    (hn : 0 < n) (hw : W 0 (q 0)) (h₀ : priced 0)
    (advance : ∀ i, i+1 < n → W i (q i) → priced i → W i (q (i+1)) → priced (i+1))
    (halt : ∀ i, i+1 = n → W i (q i) → priced i → ¬W i (q (i+1))) :
    ∃ j g, Choice n W priced q j g := by
  classical
  by_contra h
  have step (i : ℕ) (hi : i < n) (a : W i (q i)) (b : priced i) :
      W i (q (i+1)) := by
    by_contra hn
    exact h ⟨i,i,hi,Or.inl rfl,a,b,hn⟩
  have reach (i : ℕ) (hi : i < n) : W i (q i) ∧ priced i := by
    induction i with
    | zero => exact ⟨hw,h₀⟩
    | succ i ih =>
      have lt : i < n := by omega
      obtain ⟨a,b⟩ := ih lt
      have c := advance i hi a b (step i lt a b)
      refine ⟨?_,c⟩
      by_contra hn
      exact h ⟨i,i+1,lt,Or.inr rfl,a,c,hn⟩
  obtain ⟨a,b⟩ := reach (n-1) (by omega)
  exact halt (n-1) (by omega) a b (step _ (by omega) a b)

/-- When a cutoff moves, the pressure used for movement is the previous
    witness. Child charges use the actual selected cutoff. -/
theorem Choice.bound {n j g : ℕ} {W : ℕ → ℚ → Prop} {priced : ℕ → Prop} {q : ℕ → ℚ}
    (h : Choice n W priced q j g)
    (down : ∀ {x y : ℚ}, x ≤ y → W g y → W g x)
    {x : ℚ} (hx : W g x) : x < q (j+1) :=
  lt_of_not_ge (fun hu => h.ruled (down hu hx))

end Iris71.Certificate.Window

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
open Iris71.Certificate
variable {N : Net Ω (Fin 5)} {C G : ℕ} {E m z s c b x y : ℚ} {rows : Layers m}
variable {p : Projection}
local notation "unitC" => Atlas71.Physical.factor
local instance clockInf : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem Projection.AtClock.weaken (hw : p.AtClock N C rows z s c b y)
    (hs : 0 < s) (hc : 0 < c) (h : x ≤ y) : p.AtClock N C rows z s c b x :=
  fun i hi hr j d hj he hd hu =>
    (hw i hi hr j d hj he hd hu).weaken (sub_pos.mpr hu) hs hc h

theorem EitherPane.weaken (hw : EitherPane N C rows z s c b y)
    (hs : 0 < s) (hc : 0 < c) (h : x ≤ y) : EitherPane N C rows z s c b x :=
  hw.imp (fun a => a.weaken hs hc h) (fun a => a.weaken hs hc h)

theorem EitherPane.empty (hs : 0 < s) (hc : 0 < c) (hb : 0 ≤ b) :
    EitherPane N C rows z s c b 0 :=
  Or.inl fun _ _ _ _ _ _ _ hd hu => .empty hd.four (sub_pos.mpr hu) hs hc hb

theorem EitherPane.row (hw : EitherPane N C rows z s c b x)
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (i : ℕ) (hi : i < rows.n) (hr : 0 < rows.R i) (hu : z < rows.level i) :
    ∃ P : Residual4 (rows.R i), P.atClock (rows.level i-z) s c b x := by
  rcases hw with hw|hw
  · obtain ⟨j,d,hj,he,hd⟩ := hL.layer i hi hr
    exact ⟨hd.four,hw i hi hr j d hj he hd hu⟩
  obtain ⟨j,d,hj,he,hd⟩ := hR.layer i hi hr
  exact ⟨hd.four,hw i hi hr j d hj he hd hu⟩

def PaneWindow (N : Net Ω (Fin 5)) (C : ℕ) {m : ℚ} (rows : Layers m) (z b : ℚ)
    (s c : ℕ → ℚ) (i : ℕ) (x : ℚ) := EitherPane N C rows z (s i) (c i) b x

variable {qs gap cap : ℕ → ℚ} {n j g : ℕ} {priced : ℕ → Prop}

theorem selectWindow (hn : 0 < n) (h₀ : qs 0 = 0)
    (hg : 0 < gap 0) (hc : 0 < cap 0) (hb : 0 ≤ b) (hfirst : priced 0)
    (advance : ∀ i, i+1 < n → EitherPane N C rows z (gap i) (cap i) b (qs i) → priced i →
      EitherPane N C rows z (gap i) (cap i) b (qs (i+1)) → priced (i+1))
    (halt : ∀ i, i+1 = n → EitherPane N C rows z (gap i) (cap i) b (qs i) → priced i →
      ¬EitherPane N C rows z (gap i) (cap i) b (qs (i+1))) :
    ∃ i k, Window.Choice n (PaneWindow N C rows z b gap cap) priced qs i k :=
  Window.choose hn (by rw [h₀];exact EitherPane.empty hg hc hb) hfirst advance halt

/-- The actual payments need not give the movement witness. This inequality
    applies independently to both panes, even when the selected gate changes. -/
theorem window_payments {ι : Type} {U : Finset ι} {M : ι → Ideal R}
    {d : ι → ℕ} {t : ι → ℚ}
    (h : Window.Choice n (PaneWindow N C rows z b gap cap) priced qs j g)
    (hpane : p = firstProjection ∨ p = secondProjection)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (q : Weigh N G C) (hs : ScaleEq G C E) (hsg : 0 < gap g)
    (hcg : 0 < cap g) (hcs : cap g ≤ gap g) (hb : 0 ≤ b)
    (hmon : cap j ≤ cap g)
    (hn : ∀ i ∈ U, ∀ k ∈ U, M i ≤ M k → i = k)
    (hp : ∀ i ∈ U, Child (M i) (d i))
    (ht : ∀ i ∈ U, Later N C (M i) (d i) z (gap g) b (t i))
    (hl : ∀ i ∈ U, 0 ≤ t i) (hr : ∀ i ∈ U, t i ≤ cap j) :
    (∑ i ∈ U, p.payment E b (t i) (M i) (d i)) < qs (j+1) := by
  have hw := p.collect_clock q hs hsg hcg hcs hb hF hn hp ht hl (fun i hi => (hr i hi).trans hmon)
  apply h.bound (fun {_ _} h₁ h₂ => EitherPane.weaken h₂ hsg hcg h₁)
  rcases hpane with rfl|rfl
  · exact Or.inl hw
  exact Or.inr hw

end Iris71.Geo
end

namespace Iris71.Residual4
variable {R u s b Q q ρ x p p₂ p₃ δ : ℚ} (P : Residual4 R)
theorem clock_cap (hP : P.atClock u s δ b Q) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hq : 0 < q) (hQ : q ≤ Q) (hρ : 0 ≤ ρ) (hR : ρ < R)
    (hx : s ≤ x) (hu : x < u) (hp : 0 ≤ p)
    (h₂ : p₂^3 ≤ p^2*ρ) (h₃ : p₃^3 ≤ p*ρ^2)
    (ht : postBound ((s+b)/(x+b)) ((δ+b)/(x+b)) (b/(x+b)) p p₂ p₃ ρ ≤
      q*x*s) : P.r₁ < p := by
  by_contra! hle
  have hsu := hx.trans_lt hu
  have hx' := hs.trans_le hx
  have hu' := hx'.trans hu
  have hc := hδ
  have hd := (hδs).trans hx
  unfold atClock at hP
  rw [min_eq_right hsu.le,min_eq_right (hd.trans hu.le),ite_eq_right hsu.not_ge] at hP
  have hxb : 0 < x+b := by positivity
  have ha : (s+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hd' : (δ+b)/(x+b) ≤ 1 := (div_le_one hxb).mpr (by gcongr)
  have hy : b/(x+b) ≤ 1 := (div_le_one hxb).mpr (by linarith)
  have hra := P.post_bound (a:=(s+b)/(x+b)) (d:=(δ+b)/(x+b)) (y:=b/(x+b))
    hρ hR hp hle h₂ h₃ (by positivity) ha (by positivity) hd'
    (by positivity) hy
  have hm : P.post ((s+b)/(u+b)) ((δ+b)/(u+b)) (b/(u+b)) ≤
      P.post ((s+b)/(x+b)) ((δ+b)/(x+b)) (b/(x+b)) := by
    have h₁ := sub_nonneg.mpr P.step₂
    have h₂' := sub_nonneg.mpr P.step₃
    have h₃' := sub_nonneg.mpr P.step₄
    unfold post
    gcongr
  apply (hP.trans (hm.trans (hra.trans ht))).not_gt
  calc
    q * x * s < q * u * s := by gcongr
    _ ≤ Q * u * s := by gcongr
    _ = Q * u * s * δ / δ := by field_simp
end Iris71.Residual4

namespace Iris71.Certificate
open Residual4

variable {n S s δ b v r x p p₂ p₃ i : ℕ} {R u Q : ℚ}

/-- All quantities use denominator S except for the pressure lower bound v/r
and the rank floor i/n. The target time is the starting time plus x/S. -/
def clockTest (n S s δ b v r x p p₂ p₃ i : ℕ) : Prop :=
  let D := x+b
  let A := s+b
  let E := δ+b
  s ≤ x ∧ p₂^3*n ≤ p^2*i*S ∧ p₃^3*n^2 ≤ p*i^2*S^2 ∧
    r*S^2*n*D^3 ≤ v*x*s*n*D^3 + r*S*n*((x-s)*p*D^2 + A*(x-δ)*p₂*D +
      A*E*x*p₃) + r*S^2*A*E*b*i

instance : Decidable (clockTest n S s δ b v r x p p₂ p₃ i) := by
  unfold clockTest
  infer_instance

private theorem clock_algebra {n S s b v r x p p₂ p₃ i d : ℚ}
    (hn : 0 < n) (hS : 0 < S) (hr : 0 < r) (hD : 0 < x+b)
    (h : r*S^2*n*(x+b)^3 ≤ v*x*s*n*(x+b)^3 +
      r*S*n*((x-s)*p*(x+b)^2 + (s+b)*(x-d)*p₂*(x+b) + (s+b)*(d+b)*x*p₃) +
      r*S^2*(s+b)*(d+b)*b*i) :
    postBound ((s+b)/(x+b)) ((d+b)/(x+b)) (b/(x+b)) (p/S) (p₂/S) (p₃/S) (i/n) ≤
      v/r*(x/S)*(s/S) := by
  unfold postBound
  field_simp
  linarith only [h]

theorem clockTest.bound (hδs : δ ≤ s) (hn : 0 < n) (hS : S = 100000000) (hr : 0 < r) (hb : 0 < b)
    (h : clockTest n S s δ b v r x p p₂ p₃ i) :
    rat S s ≤ rat S x ∧
    rat S p₂ ^ 3 ≤ rat S p ^ 2 * strip n i ∧
    rat S p₃ ^ 3 ≤ rat S p * strip n i ^ 2 ∧
    postBound ((rat S s+rat S b)/(rat S x+rat S b))
      ((rat S δ+rat S b)/(rat S x+rat S b)) (rat S b/(rat S x+rat S b))
      (rat S p) (rat S p₂) (rat S p₃) (strip n i) ≤ rat r v*rat S x*rat S s := by
  obtain ⟨hx,h₂,h₃,ht⟩ := h
  have hS₀ : 0 < S := by omega
  have hS' : 0 < (S:ℚ) := by exact_mod_cast hS₀
  have hn' : 0 < (n:ℚ) := by exact_mod_cast hn
  have hr' : 0 < (r:ℚ) := by exact_mod_cast hr
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  refine ⟨(rat_le hS₀).mpr hx,?_,?_,?_⟩
  · have ht' : (p₂:ℚ)^3*n ≤ (p:ℚ)^2*i*S := by exact_mod_cast h₂
    unfold rat strip
    field_simp
    linarith only [ht']
  · have ht' : (p₃:ℚ)^3*n^2 ≤ (p:ℚ)*i^2*S^2 := by exact_mod_cast h₃
    unfold rat strip
    field_simp
    linarith only [ht']
  · have hd : δ ≤ x := hδs.trans hx
    unfold rat strip
    rw [←add_div,←add_div,←add_div,div_div_div_cancel_right₀ hS'.ne',
      div_div_div_cancel_right₀ hS'.ne',div_div_div_cancel_right₀ hS'.ne']
    apply clock_algebra hn' hS' hr' (by positivity)
    rw [←Nat.cast_sub hx,←Nat.cast_sub hd]
    exact_mod_cast ht

theorem clockTest.sound (hδ : 0 < δ) (hδs : δ ≤ s) (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r) (hv : 0 < v)
    (h : clockTest n S s δ b v r x p p₂ p₃ i)
    {P : Residual4 R} (hP : P.atClock u (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R) (hu : rat S x < u) :
    P.r₁ < rat S p := by
  have hS₀ : 0 < S := by omega
  obtain ⟨hx,h₂,h₃,ht⟩ := clockTest.bound hδs hn hS hr hb h
  exact P.clock_cap hP (rat_pos hS₀ hs) (rat_pos hS₀ hδ) ((rat_le hS₀).mpr hδs) (rat_pos hS₀ hb) (rat_pos hr hv)
    hQ (strip_nonneg n i) hR hx hu (rat_nonneg _ _) h₂ h₃ ht

end Iris71.Certificate

namespace Iris71.Certificate
variable {mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable {R Q w : ℚ} {P : Residual4 R} {U : Residual3 R}

def timedLimit (n S t s δ b v r «X» p p₂ p₃ i : ℕ) : Bool :=
  decide (S ≤ p ∨ t ≤ «X» ∧ 0 < v ∧ clockTest n S s δ b v r («X»-t) p p₂ p₃ i)

theorem timedLimit.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r)
    (h : timedLimit n S t s δ b v r «X» p p₂ p₃ i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R) (hw : rat S «X» < w) :
    P.r₁ ≤ rat S p := by
  have hS₀ : 0 < S := by omega
  unfold timedLimit at h
  rcases of_decide_eq_true h with hp | ⟨ht,hv,hc⟩
  · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀ : 0 < (S:ℚ))).mpr
      (by exact_mod_cast hp))
  have htw : rat S t < w := ((rat_le hS₀).mpr ht).trans_lt hw
  exact (clockTest.sound hδ hδs hn hS hs hδ hδs hb hr hv hc (hP htw) hQ hR
    (by rw [rat_sub ht]; linarith only [hw])).le

def timedGTest (n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  decide (z ≤ «X») && timedLimit n S t s δ b v r «X» p p₂ p₃ i &&
    motionGTest n S a T («X»-z) p u l f i

def timedHTest (n S t s δ b v r z a T «X» p p₂ p₃ u l i : ℕ) : Bool :=
  decide (z ≤ «X») && timedLimit n S t s δ b v r «X» p p₂ p₃ i &&
    motionHTest n S a T («X»-z) p u l i

theorem timedGTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r)
    (h : timedGTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : R ≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃)
    (hcost : (max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤
      (rat S T)^2*(U.r₁^2-U.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [timedGTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := timedLimit.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
  let y := min 1 (4*P.r₁-3*U.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
  have hy₁ : y ≤ 1 := min_le_left ..
  have ha : 3*U.r₁+y ≤ 4*rat S p := by
    have hd : y ≤ 4*P.r₁-3*U.r₁ := min_le_right ..
    linarith only [hd,hcap]
  have hvol : U.r₁*R ≤ y*U.r₂^2 := by
    calc
      U.r₁*R ≤ U.r₁*(y*U.r₃) := mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
      _ = y*(U.r₁*U.r₃) := by ring
      _ ≤ y*U.r₂^2 := mul_le_mul_of_nonneg_left U.hodge₂ hy.le
  have hlt := motionGTest.sound hS₀ hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
    hy₁ ha hvol hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

theorem timedHTest.sound (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r)
    (h : timedHTest n S t s δ b v r z a T «X» p p₂ p₃ u l i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hcost : (max 0 (w-rat S z-rat S a*(1-P.r₁)))^2 ≤
      (rat S T)^2*(P.r₁^2-P.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [timedHTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := timedLimit.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
  have hlt := motionHTest.sound hS₀ hn hm hR (P.toResidual3.pos₁ hR₀)
    (P.toResidual3.pos₂ hR₀).le hcap (P.rank₂ hR₀) hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

def timedJTest (n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  decide (z ≤ «X») && timedLimit n S t s δ b v r «X» p p₂ p₃ i &&
    motionJTest n S a T («X»-z) p u l f i

theorem timedJTest.sound {V : Residual4 R} (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s)
    (hb : 0 < b) (hr : 0 < r)
    (h : timedJTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : R ≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
    (hcost : (max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
      (rat S T)^2*(V.r₁^2-V.r₂)) :
    w ≤ rat S «X» := by
  by_contra! hw
  simp only [timedJTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hp⟩,hm⟩ := h
  have hS₀ : 0 < S := by omega
  have hR₀ := (strip_nonneg n i).trans_lt hR
  have hcap := timedLimit.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
  let y := min 1 (1+4*P.r₁-4*V.r₁)
  have hy : 0 < y := pos_of_mul_pos_left (hR₀.trans_le hlink) (hR₀.le.trans V.rank₄)
  have hy₁ : y ≤ 1 := min_le_left ..
  have ha : 4*V.r₁+y ≤ 1+4*rat S p := by
    have hd : y ≤ 1+4*P.r₁-4*V.r₁ := min_le_right ..
    linarith only [hd,hcap]
  have h₁ := V.toResidual3.pos₁ hR₀
  have h₂ := V.toResidual3.pos₂ hR₀
  have h₃ := V.toResidual3.pos₃ hR₀
  have hvol : V.r₁^2*R ≤ y*V.r₂^3 := by
    calc
      _ ≤ V.r₁^2*(y*V.r₄) := mul_le_mul_of_nonneg_left hlink (sq_nonneg _)
      _ = y*(V.r₁^2*V.r₄) := by ring
      _ ≤ y*V.r₂^3 := by
        apply mul_le_mul_of_nonneg_left _ hy.le
        apply le_of_mul_le_mul_left _ h₂
        calc
          _ = V.r₁^2*(V.r₂*V.r₄) := by ring
          _ ≤ V.r₁^2*V.r₃^2 := mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
          _ = (V.r₁*V.r₃)^2 := by ring
          _ ≤ (V.r₂^2)^2 := pow_le_pow_left₀ (mul_nonneg h₁.le h₃.le) V.hodge₂ _
          _ = _ := by ring
  have hlt := motionJTest.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol hcost
  rw [rat_sub hz] at hlt
  linarith only [hlt,hw]

def timedTest (mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
  if mode = 3 then timedGTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i
  else if mode = 4 then timedHTest n S t s δ b v r z a T «X» p p₂ p₃ u l i
  else timedJTest n S t s δ b v r z a T «X» p p₂ p₃ u l f i

theorem timedTest.sound {a₀ z₀ : ℚ}
    (hn : 0 < n) (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < r)
    (h : timedTest mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
    (hP : rat S t < w → P.atClock (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
    (hQ : rat r v ≤ Q) (hR : strip n i < R)
    (hlink : Motion.Alignment P mode U)
    (ha : a₀ ≤ rat S a) (hz : z₀ ≤ rat S z)
    (hcost : (max 0 (w-z₀-a₀*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂)) :
    w ≤ rat S «X» := by
  have hc : (max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤ (rat S T)^2*(U.r₁^2-U.r₂) := by
    exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
      (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
      hcost
  cases hlink with
  | base V hv => exact timedGTest.sound hn hS hs hδ hδs hb hr h hP hQ hR hv hc
  | left => exact timedHTest.sound hn hS hs hδ hδs hb hr h hP hQ hR hc
  | right V hv => exact timedJTest.sound hn hS hs hδ hδs hb hr h hP hQ hR hv hc

end Iris71.Certificate

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Certificate (rat rat_nonneg)
open Iris71.Certificate.Corridor
open scoped Classical
local notation "unitC" => Atlas71.Physical.factor
local instance selInf : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

variable {M C G : ℕ} {N : Net Ω (Fin 5)} {E : ℚ} {rows : Layers (value M)}
variable {r i j : Bin} {l : List Bin} {p : Projection}

def Active (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ} (rows : Layers (value M)) (r : Bin) (q : ℕ) :=
  EitherPane N C rows (value 215000) (value r.gap) (value (r.stop-215000))
    (value 170000) (rat 200 q)

def Prices (f : ℕ) (bins : List Bin) (k b : ℕ) : Prop :=
  (k=1024 ∧ b=f) ∨ ∃ r ∈ bins, 0 < r.k ∧ k=r.k ∧ b=r.fee

structure Located (N : Net Ω (Fin 5)) (C : ℕ) {M : ℕ} (rows : Layers (value M))
    (fees : ℕ → ℕ → Prop) (bins : List Bin) (i j : Bin) : Prop where
  row : i ∈ bins
  chosen : j ∈ bins
  valid : i.check = true
  valid' : j.check = true
  gap : i.gap ≤ j.gap
  stop : i.stop ≤ j.stop
  adjacent : i = j ∨ i.hi = j.lo
  lower : Active N C rows i i.lo
  good : Ticketed rows fees j.gap
  upper : ¬Active N C rows j i.hi

lemma clock_range (h : i.check = true) : 0 < value i.gap ∧
    0 < value (i.stop-215000) ∧ value (i.stop-215000) ≤ value 5196000 ∧
    value 5196000 ≤ value i.gap := by
  simp only [Bin.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,h₁,h₂,h₃⟩,_⟩ := h
  exact ⟨Dual.val_pos (by omega),Dual.val_pos (by omega),Dual.val_le.mpr (by omega),Dual.val_le.mpr h₃⟩

lemma Active.witness (ha : Active N C rows r r.hi) (hr : r.check = true)
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows) :
    Witness rows r := by
  exact EitherPane.row ha hL hR

theorem locate {f : ℕ} (first : r.first M f = true) (rt : Route M r l)
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows) :
    ∃ i j, Located N C rows (Prices f (r::l)) (r::l) i j := by
  have all (a : Bin) (ha : a ∈ r::l) : a.check = true := by
    clear first
    induction rt with
    | last u ht =>
      obtain rfl := List.mem_singleton.mp ha
      exact ((Bool.and_eq_true _ _).mp ht).1
    | step u v l ht _ ih =>
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ((Bool.and_eq_true _ _).mp ht).1
      exact ih ha
  have init : Active N C rows r r.lo := by
    obtain ⟨hs,hc,_⟩ := clock_range (all r (by simp))
    have hl : r.lo = 0 := by
      simp only [Bin.first,decide_eq_true_eq] at first
      exact first.1
    unfold Active
    rw [hl,show rat 200 0 = 0 by norm_num [rat]]
    exact EitherPane.empty hs hc (Dual.val_nn _)
  obtain ⟨i,hi,j,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := rt.select (A:=Active N C rows)
    (fees:=Prices f (r::l)) (fun a ha q => q.witness (all a ha) hL hR)
    (fun a ha hk => Or.inr ⟨a,ha,hk,rfl,rfl⟩) init
    ⟨1024,f,Or.inl ⟨rfl,rfl⟩,Iris71.Certificate.Corridor.start rows first⟩
  exact ⟨i,j,hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

theorem Located.payment {fees : ℕ → ℕ → Prop} (h : Located N C rows fees l i j)
    {ι : Type} {U : Finset ι} {F : ι → Ideal R} {d : ι → ℕ} {t : ι → ℚ}
    (hpane : p = firstProjection ∨ p = secondProjection)
    (hF : Focus N p.π fourSlots (rest p.o Atlas71.Physical.Revised.limits) (unitC C) 4 rows)
    (q : Weigh N G C) (hs : ScaleEq G C E)
    (hn : ∀ a ∈ U, ∀ k ∈ U, F a ≤ F k → a = k)
    (hp : ∀ a ∈ U, Child (F a) (d a))
    (ht : ∀ a ∈ U, Later N C (F a) (d a) (value 215000) (value j.gap) (value 170000) (t a))
    (hl : ∀ a ∈ U, 0 ≤ t a) (hr : ∀ a ∈ U, t a ≤ value (i.stop-215000)) :
    (∑ a ∈ U, p.payment E (value 170000) (t a) (F a) (d a)) < rat 200 i.hi := by
  obtain ⟨hg,hc,h₁,h₂⟩ := clock_range h.valid'
  have hmon : value (i.stop-215000) ≤ value (j.stop-215000) :=
    Dual.val_le.mpr (Nat.sub_le_sub_right h.stop _)
  have hw := p.collect_clock q hs hg hc (h₁.trans h₂) (Dual.val_nn _) hF hn hp ht hl
    (fun a ha => (hr a ha).trans hmon)
  by_contra! hu
  apply h.upper
  have hu' := hw.weaken hg hc hu
  rcases hpane with rfl|rfl
  · exact Or.inl hu'
  exact Or.inr hu'
end Iris71.Geo
end

namespace Iris71.Certificate.Corridor
open Finset

/-- The length of a block and its exact untruncated charge. The same
    block can be clipped at several different cutoffs. -/
structure Block where
  len : ℕ
  cost : ℕ

def blockSum (f : ℕ → ℕ) (z n : ℕ) := sumN n (fun i => f (z+i))

def covered (f : ℕ → ℕ) : ℕ → List Block → Bool
  | _, [] => true
  | z, b::t => decide (blockSum f z b.len = b.cost) && covered f (z+b.len) t

def length : List Block → ℕ
  | [] => 0
  | b::t => b.len + length t

def invoice (v : ℕ) : List Block → ℕ
  | [] => 0
  | b::t => min (v*b.len) b.cost + invoice v t

theorem block_bound {f : ℕ → ℕ} {bs : List Block} {z : ℕ} (v : ℕ)
    (h : covered f z bs = true) :
    (∑ i ∈ range (length bs), min v (f (z+i))) ≤ invoice v bs := by
  induction bs generalizing z with
  | nil => simp [length,invoice]
  | cons b t ih =>
    simp only [covered,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [length,invoice,sum_range_add]
    refine Nat.add_le_add (le_min ?_ ?_) ?_
    · exact (sum_le_sum (s:=range b.len) (g:=fun _ => v)
        (fun i _ => min_le_left _ _)).trans (by simp [Nat.mul_comm])
    · rw [←h.1,blockSum,sumN_eq]
      exact sum_le_sum fun i _ => min_le_right ..
    · simpa only [Nat.add_assoc] using ih h.2

def denominator : ℕ := 92151602049024 * 3120000 * 276800

structure Shape where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ

def Shape.fits (p : Shape) (n : ℕ) : Bool :=
  decide (n*p.u ≤ 88021 ∧ n*p.v ≤ 28892 ∧ n*p.a ≤ 3119999 ∧ n*p.b ≤ 276799)

def boxes (d w : ℕ) : ℕ :=
  let j := (w+1)/2
  let k := (d+1)/2
  if 2*j ≤ d then (j+1)^2*(d-j+1) else 2*(k+1)^2*(d+1-k+1)

def Shape.room (p : Shape) (n : ℕ) : ℕ :=
  boxes (88021-n*p.u) (28892-n*p.v) * ((3119999-n*p.a+1)*(276799-n*p.b+1))

def Shape.cell (p : Shape) (i : ℕ) := 6144*p.room (i+1)

def Shape.sound (p : Shape) (t : List Block) : Bool :=
  (!p.fits (length t+1)) && covered p.cell 0 t

def billed (t : List Block) (w : ℕ) (fees : List (ℕ × ℕ)) : Bool :=
  fees.all fun q => decide (100000000*w*invoice (q.1*denominator) t <
    1024*q.2*3*88024*denominator)

def Licensed (p : Shape) (w : ℕ) (fees : List (ℕ × ℕ)) : Prop :=
  ∃ n, p.fits (n+1) = false ∧ ∀ k f, (k,f) ∈ fees →
    100000000*w*sumN n (fun i => min (k*denominator) (6144*p.room (i+1))) <
      1024*f*3*88024*denominator

theorem license {p : Shape} {t : List Block} {w : ℕ} {fees : List (ℕ × ℕ)}
    (hs : p.sound t = true) (h : billed t w fees = true) : Licensed p w fees := by
  simp only [Shape.sound,Bool.and_eq_true,Bool.not_eq_true'] at hs
  refine ⟨length t, hs.1, ?_⟩
  intro k f hk
  have h₀ := of_decide_eq_true (List.all_eq_true.mp h (k,f) hk)
  have hv := block_bound (k*denominator) hs.2
  simp only [Nat.zero_add,Shape.cell] at hv
  rw [sumN_eq]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) h₀

/-- The extra degrees removed by the strengthened forced-factor argument. -/
def Shape.bump (n : ℕ) : ℕ := if 6500 ≤ n then n-2 else 0

def Shape.fastFits (p : Shape) (n : ℕ) : Bool :=
  decide (n*p.u + Shape.bump n ≤ 88021 ∧ n*p.v + Shape.bump n ≤ 28892 ∧
    n*p.a ≤ 3119999 ∧ n*p.b ≤ 276799)

def Shape.fastRoom (p : Shape) (n : ℕ) : ℕ :=
  boxes (88021-n*p.u-Shape.bump n) (28892-n*p.v-Shape.bump n) *
    ((3119999-n*p.a+1)*(276799-n*p.b+1))

def Shape.fastCell (p : Shape) (i : ℕ) := 6144*p.fastRoom (i+1)

def Shape.fastSound (p : Shape) (t : List Block) : Bool :=
  (!p.fastFits (length t+1)) && covered p.fastCell 0 t

def EnhancedLicensed (p : Shape) (w : ℕ) (fees : List (ℕ × ℕ)) : Prop :=
  ∃ n, p.fastFits (n+1) = false ∧ ∀ k f, (k,f) ∈ fees →
    100000000*w*sumN n (fun i => min (k*denominator) (6144*p.fastRoom (i+1))) <
      1024*f*3*88024*denominator

theorem fastLicense {p : Shape} {t : List Block} {w : ℕ} {fees : List (ℕ × ℕ)}
    (hs : p.fastSound t = true) (h : billed t w fees = true) : EnhancedLicensed p w fees := by
  simp only [Shape.fastSound,Bool.and_eq_true,Bool.not_eq_true'] at hs
  refine ⟨length t, hs.1, ?_⟩
  intro k f hk
  have h₀ := of_decide_eq_true (List.all_eq_true.mp h (k,f) hk)
  have hv := block_bound (k*denominator) hs.2
  simp only [Nat.zero_add,Shape.fastCell] at hv
  rw [sumN_eq]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) h₀

end Iris71.Certificate.Corridor

namespace Iris71.Certificate.Corridor
open Finset
variable {μ : ℚ}
theorem icount (rows : Layers μ) (a : ℕ) (m L₀ W : ℕ) (cap : ℕ → ℚ)
    (hc : ∀ i, 0 ≤ cap i)
    (ha : ∀ i < rows.n, L₀+m*W ≤ i → rows.R i ≤ 0)
    (hb : ∀ j < m, ∀ i < rows.n, L₀+j*W ≤ i → min (a:ℚ) (1024*rows.R i) ≤ cap j) :
    (∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)) ≤ a*(L₀:ℚ) + (W:ℚ)*∑ j ∈ range m, cap j := by
  let f := fun i => if i < rows.n then min (a:ℚ) (1024*rows.R i) else 0
  have first : ∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i) ≤ ∑ i ∈ range (L₀+m*W), f i := by
    rw [show (∑ i ∈ range rows.n, min (a:ℚ) (1024*rows.R i)) = ∑ i ∈ range rows.n, f i from
      sum_congr rfl (fun i hi => (if_pos (mem_range.mp hi)).symm)]
    rcases le_total rows.n (L₀+m*W) with h|h
    · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
      intro i _ hi
      simp [f,mt mem_range.mpr hi]
    have hs := sum_le_sum_of_subset_of_nonneg (f:=fun i => -f i) (range_mono h) (by
      intro i hi hi'
      rw [neg_nonneg,show f i = min (a:ℚ) (1024*rows.R i) from if_pos (mem_range.mp hi)]
      exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _ (mem_range.mp hi) (le_of_not_gt (mt mem_range.mpr hi')))))
    simpa only [sum_neg_distrib,neg_le_neg_iff] using hs
  have aux (k : ℕ) (hk : k ≤ m) :
      ∑ i ∈ range (L₀+k*W), f i ≤ a*(L₀:ℚ)+(W:ℚ)*∑ j ∈ range k, cap j := by
    induction k with
    | zero =>
      simp only [zero_mul,add_zero,sum_range_zero,mul_zero]
      calc
        _ ≤ ∑ _ ∈ range L₀, (a:ℚ) := by
          apply sum_le_sum
          intro i _
          unfold f
          split
          · exact min_le_left _ _
          exact Nat.cast_nonneg _
        _ = _ := by simp [mul_comm]
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,sum_range_add,sum_range_succ,mul_add,← add_assoc]
      refine add_le_add (ih (by omega)) ?_
      calc
        _ ≤ ∑ _ ∈ range W, cap k := by
          apply sum_le_sum
          intro i _
          unfold f
          split
          · exact hb k hk _ ‹_› (Nat.le_add_right _ _)
          exact hc _
        _ = _ := by simp
  exact first.trans (aux m le_rfl)

def clipped (a x : ℕ) := min (a*denominator) (6144*x)
def allowed (x : ℕ) : ℚ := 6*(x:ℚ)/denominator
variable {M s w h : ℕ} {rows : Layers (value M)} {p : Shape} {fees : List (ℕ × ℕ)}
def available (fees : List (ℕ × ℕ)) (k f : ℕ) := (k,f) ∈ fees
def Forces (rows : Layers (value M)) (s h w : ℕ) (p : Shape) :=
  ∀ i < rows.n, 0 < rows.R i → ∀ j : ℕ,
    value (s+215100)*rows.scale+(j:ℚ)*(w*h:ℕ) < (i:ℚ)+1 →
    p.fits (j+1) = true ∧ rows.R i ≤ allowed (p.room (j+1))
theorem Licensed.excludes (ht : Licensed p w fees) (hh : 0 < h)
    (hs : rows.scale = (3*h*88024:ℕ)) (hm : Ticketed rows (available fees) s)
    (hb : Forces rows s h w p) : False := by
  let z := value (s+215100)
  have hz : 0 ≤ z := rat_nonneg _ _
  obtain ⟨m,hf,hc⟩ := ht
  let L₀ := ⌊z*rows.scale⌋₊
  have hl : (L₀:ℚ) ≤ z*rows.scale := Nat.floor_le (mul_nonneg hz rows.pos.le)
  have hu : z*rows.scale < (L₀:ℚ)+1 := Nat.lt_floor_add_one _
  have step (j i : ℕ) (hi : i < rows.n) (hr : 0 < rows.R i) (hx : L₀+j*(w*h) ≤ i) :=
    hb i hi hr j (by
      have hy : (L₀:ℚ)+j*(w*h:ℕ) ≤ i := by exact_mod_cast hx
      linarith only [hy,hu])
  have hd : 0 < (denominator:ℚ) := by exact_mod_cast (show 0 < denominator by decide)
  obtain ⟨a,b,hab,ht⟩ := hm
  change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale ≤ _ at ht
  let cost := fun j => clipped a (p.room (j+1))
  have nn (j : ℕ) : 0 ≤ (cost j:ℚ)/denominator := by positivity
  have bound := icount rows a m L₀ (w*h) _ nn (by
    intro i hi hx
    exact le_of_not_gt fun hr => Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
    intro j _ i hi hx
    rcases le_or_gt (rows.R i) 0 with hr|hr
    · exact (min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
    have h := (step j i hi hr hx).2
    unfold allowed at h
    apply (le_div_iff₀ hd).mpr
    unfold cost clipped
    rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
    apply min_le_min le_rfl
    push_cast
    linarith only [(le_div_iff₀ hd).mp h])
  have he := ht.trans bound
  rw [add_mul,mul_assoc] at he
  have hh₁ := le_of_add_le_add_left (he.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
  rw [← sum_div,hs] at hh₁
  let S := sumN m cost
  have hS : ∑ j ∈ range m, (cost j:ℚ) = (S:ℚ) := by unfold S;rw [sumN_eq,Nat.cast_sum]
  rw [hS,← mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
  have good : 100000000*(w:ℚ)*S < 1024*(b:ℚ)*3*88024*denominator := by
    exact_mod_cast (show 100000000*w*S < 1024*b*3*88024*denominator from hc a b hab)
  push_cast at hh₁
  linarith only [hh₁,mul_lt_mul_of_pos_right good (show 0 < (h:ℚ) by positivity)]

def EnhancedForces (rows : Layers (value M)) (s h w : ℕ) (p : Shape) :=
  ∀ i < rows.n, 0 < rows.R i → ∀ j : ℕ,
    value (s+215100)*rows.scale+(j:ℚ)*(w*h:ℕ) < (i:ℚ)+1 →
    p.fastFits (j+1) = true ∧ rows.R i ≤ allowed (p.fastRoom (j+1))
theorem EnhancedLicensed.excludes (ht : EnhancedLicensed p w fees) (hh : 0 < h)
    (hs : rows.scale = (3*h*88024:ℕ)) (hm : Ticketed rows (available fees) s)
    (hb : EnhancedForces rows s h w p) : False := by
  let z := value (s+215100)
  have hz : 0 ≤ z := rat_nonneg _ _
  obtain ⟨m,hf,hc⟩ := ht
  let L₀ := ⌊z*rows.scale⌋₊
  have hl : (L₀:ℚ) ≤ z*rows.scale := Nat.floor_le (mul_nonneg hz rows.pos.le)
  have hu : z*rows.scale < (L₀:ℚ)+1 := Nat.lt_floor_add_one _
  have step (j i : ℕ) (hi : i < rows.n) (hr : 0 < rows.R i) (hx : L₀+j*(w*h) ≤ i) :=
    hb i hi hr j (by
      have hy : (L₀:ℚ)+j*(w*h:ℕ) ≤ i := by exact_mod_cast hx
      linarith only [hy,hu])
  have hd : 0 < (denominator:ℚ) := by exact_mod_cast (show 0 < denominator by decide)
  obtain ⟨a,b,hab,ht⟩ := hm
  change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale ≤ _ at ht
  let cost := fun j => clipped a (p.fastRoom (j+1))
  have nn (j : ℕ) : 0 ≤ (cost j:ℚ)/denominator := by positivity
  have bound := icount rows a m L₀ (w*h) _ nn (by
    intro i hi hx
    exact le_of_not_gt fun hr => Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
    intro j _ i hi hx
    rcases le_or_gt (rows.R i) 0 with hr|hr
    · exact (min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
    have h := (step j i hi hr hx).2
    unfold allowed at h
    apply (le_div_iff₀ hd).mpr
    unfold cost clipped
    rw [Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
    apply min_le_min le_rfl
    push_cast
    linarith only [(le_div_iff₀ hd).mp h])
  have he := ht.trans bound
  rw [add_mul,mul_assoc] at he
  have hh₁ := le_of_add_le_add_left (he.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
  rw [← sum_div,hs] at hh₁
  let S := sumN m cost
  have hS : ∑ j ∈ range m, (cost j:ℚ) = (S:ℚ) := by unfold S;rw [sumN_eq,Nat.cast_sum]
  rw [hS,← mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
  have good : 100000000*(w:ℚ)*S < 1024*(b:ℚ)*3*88024*denominator := by
    exact_mod_cast (show 100000000*w*S < 1024*b*3*88024*denominator from hc a b hab)
  push_cast at hh₁
  linarith only [hh₁,mul_lt_mul_of_pos_right good (show 0 < (h:ℚ) by positivity)]
end Iris71.Certificate.Corridor

namespace Iris71.Certificate.Corridor
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
def fees1 : List (ℕ × ℕ) := [(122,1918148),(429,4622383),(559,5312092),(636,5622715),(692,5807336),(728,5910461),(764,6000688),(795,6068081),(829,6131332),(863,6183711),(907,6235818),(956,6273645),(1024,6292167)]
def fees2 : List (ℕ × ℕ) := [(164,2432840),(455,4870154),(575,5485785),(651,5784613),(698,5937193),(743,6064057),(789,6172226),(834,6257779),(888,6334984),(947,6388805),(1024,6413170)]
def fees3 : List (ℕ × ℕ) := [(302,3707416),(505,4995010),(600,5407867),(663,5625851),(687,5700863),(731,5826605),(766,5912655),(796,5976866),(829,6037593),(863,6089585),(906,6140397),(955,6178572),(1024,6199157)]
def fees4 : List (ℕ × ℕ) := [(425,4559917),(614,5459982),(770,5921720),(916,6149873),(1024,6199157)]
def shape0 : Shape := ⟨154,0,0,0⟩
def parts0 : List Block := [⟨265,15581833229070954080501760000000⟩,⟨306,4600161530011482516357120000000⟩]
theorem ready0 : shape0.sound parts0 = true := by decide +kernel
theorem certified1_0 : Licensed shape0 52 fees1 := license ready0 (by decide +kernel)
theorem certified2_0 : Licensed shape0 53 fees2 := license ready0 (by decide +kernel)
theorem certified3_0 : Licensed shape0 49 fees3 := license ready0 (by decide +kernel)
theorem certified4_0 : Licensed shape0 34 fees4 := license ready0 (by decide +kernel)
def shape1 : Shape := ⟨122,12,0,0⟩
def parts1 : List Block := [⟨147,9970775471990439369768960000000⟩,⟨160,6891780123876651077468160000000⟩,⟨167,3698523810857646994489344000000⟩,⟨63,649498392175568052289536000000⟩,⟨8,112452538383369158787072000000⟩,⟨176,577904345775564210044928000000⟩]
theorem ready1 : shape1.sound parts1 = true := by decide +kernel
theorem certified1_1 : Licensed shape1 52 fees1 := license ready1 (by decide +kernel)
theorem certified2_1 : Licensed shape1 53 fees2 := license ready1 (by decide +kernel)
theorem certified3_1 : Licensed shape1 49 fees3 := license ready1 (by decide +kernel)
theorem certified4_1 : Licensed shape1 34 fees4 := license ready1 (by decide +kernel)
def shape2 : Shape := ⟨108,19,0,0⟩
def parts2 : List Block := [⟨161,10541815315344705796964352000000⟩,⟨179,6819957957804246450044928000000⟩,⟨252,3855612179052259425386496000000⟩,⟨223,537617766132376594808832000000⟩]
theorem ready2 : shape2.sound parts2 = true := by decide +kernel
theorem certified1_2 : Licensed shape2 52 fees1 := license ready2 (by decide +kernel)
theorem certified2_2 : Licensed shape2 53 fees2 := license ready2 (by decide +kernel)
theorem certified3_2 : Licensed shape2 49 fees3 := license ready2 (by decide +kernel)
theorem certified4_2 : Licensed shape2 34 fees4 := license ready2 (by decide +kernel)
def shape3 : Shape := ⟨99,22,0,0⟩
def parts3 : List Block := [⟨168,10844680786823289671516160000000⟩,⟨188,6811799295319136777797632000000⟩,⟨134,2498330843684432718594048000000⟩,⟨120,1141568117341034769285120000000⟩,⟨279,604480479486196193427456000000⟩]
theorem ready3 : shape3.sound parts3 = true := by decide +kernel
theorem certified1_3 : Licensed shape3 52 fees1 := license ready3 (by decide +kernel)
theorem certified2_3 : Licensed shape3 53 fees2 := license ready3 (by decide +kernel)
theorem certified3_3 : Licensed shape3 49 fees3 := license ready3 (by decide +kernel)
theorem certified4_3 : Licensed shape3 34 fees4 := license ready3 (by decide +kernel)
def shape4 : Shape := ⟨94,24,0,0⟩
def parts4 : List Block := [⟨173,11038610892779366210076672000000⟩,⟨199,6847480361622169245450240000000⟩,⟨115,2032512041205777684234240000000⟩,⟨124,1173583942300464854335488000000⟩,⟨325,653390971353624339283968000000⟩]
theorem ready4 : shape4.sound parts4 = true := by decide +kernel
theorem certified1_4 : Licensed shape4 52 fees1 := license ready4 (by decide +kernel)
theorem certified2_4 : Licensed shape4 53 fees2 := license ready4 (by decide +kernel)
theorem certified3_4 : Licensed shape4 49 fees3 := license ready4 (by decide +kernel)
theorem certified4_4 : Licensed shape4 34 fees4 := license ready4 (by decide +kernel)
def shape5 : Shape := ⟨90,25,0,0⟩
def parts5 : List Block := [⟨173,11032994667300862889558016000000⟩,⟨200,6865302917851922143641600000000⟩,⟨115,2028075161299957677293568000000⟩,⟨126,1193390706600540638281728000000⟩,⟨364,690042439699766515335168000000⟩]
theorem ready5 : shape5.sound parts5 = true := by decide +kernel
theorem certified1_5 : Licensed shape5 52 fees1 := license ready5 (by decide +kernel)
theorem certified2_5 : Licensed shape5 53 fees2 := license ready5 (by decide +kernel)
theorem certified3_5 : Licensed shape5 49 fees3 := license ready5 (by decide +kernel)
theorem certified4_5 : Licensed shape5 34 fees4 := license ready5 (by decide +kernel)
def shape6 : Shape := ⟨85,26,0,0⟩
def parts6 : List Block := [⟨183,11513086880500278827679744000000⟩,⟨204,6723412125633867467980800000000⟩,⟨103,1763396345771223234379776000000⟩,⟨129,1221682119814504412872704000000⟩,⟨345,713974395895877845647360000000⟩,⟨71,1868828152792092770304000000⟩]
theorem ready6 : shape6.sound parts6 = true := by decide +kernel
theorem certified1_6 : Licensed shape6 52 fees1 := license ready6 (by decide +kernel)
theorem certified2_6 : Licensed shape6 53 fees2 := license ready6 (by decide +kernel)
theorem certified3_6 : Licensed shape6 49 fees3 := license ready6 (by decide +kernel)
theorem certified4_6 : Licensed shape6 34 fees4 := license ready6 (by decide +kernel)
def shape7 : Shape := ⟨81,27,0,0⟩
def parts7 : List Block := [⟨182,11458464154261900477857792000000⟩,⟨218,7022199283695267127492608000000⟩,⟨89,1471776993666922663378944000000⟩,⟨129,1220816057026860105596928000000⟩,⟨351,716800776915119486533632000000⟩,⟨101,2116179307745388527616000000⟩]
theorem ready7 : shape7.sound parts7 = true := by decide +kernel
theorem certified1_7 : Licensed shape7 52 fees1 := license ready7 (by decide +kernel)
theorem certified2_7 : Licensed shape7 53 fees2 := license ready7 (by decide +kernel)
theorem certified3_7 : Licensed shape7 49 fees3 := license ready7 (by decide +kernel)
theorem certified4_7 : Licensed shape7 34 fees4 := license ready7 (by decide +kernel)
def shape8 : Shape := ⟨76,28,0,0⟩
def parts8 : List Block := [⟨183,11509887382235513326927872000000⟩,⟨203,6692446582489962291658752000000⟩,⟨103,1765406525106024512225280000000⟩,⟨128,1214137537623812229562368000000⟩,⟨341,710512433462643366297600000000⟩,⟨73,1785592897578487775232000000⟩]
theorem ready8 : shape8.sound parts8 = true := by decide +kernel
theorem certified1_8 : Licensed shape8 52 fees1 := license ready8 (by decide +kernel)
theorem certified2_8 : Licensed shape8 53 fees2 := license ready8 (by decide +kernel)
theorem certified3_8 : Licensed shape8 49 fees3 := license ready8 (by decide +kernel)
theorem certified4_8 : Licensed shape8 34 fees4 := license ready8 (by decide +kernel)
def shape9 : Shape := ⟨71,29,0,0⟩
def parts9 : List Block := [⟨183,11514350831743041261797376000000⟩,⟨203,6693653490078758602014720000000⟩,⟨102,1747426888309769229828096000000⟩,⟨127,1203473195170914924232704000000⟩,⟨322,685093071923237757911040000000⟩,⟨59,1499617285450534748160000000⟩]
theorem ready9 : shape9.sound parts9 = true := by decide +kernel
theorem certified1_9 : Licensed shape9 52 fees1 := license ready9 (by decide +kernel)
theorem certified2_9 : Licensed shape9 53 fees2 := license ready9 (by decide +kernel)
theorem certified3_9 : Licensed shape9 49 fees3 := license ready9 (by decide +kernel)
theorem certified4_9 : Licensed shape9 34 fees4 := license ready9 (by decide +kernel)
def shape10 : Shape := ⟨62,30,0,0⟩
def parts10 : List Block := [⟨177,11288272286348685109886976000000⟩,⟨202,6939603015732544154370048000000⟩,⟨115,2031192864616995610951680000000⟩,⟨125,1183309159388096692224000000000⟩,⟨344,652729961525366485942272000000⟩]
theorem ready10 : shape10.sound parts10 = true := by decide +kernel
theorem certified1_10 : Licensed shape10 52 fees1 := license ready10 (by decide +kernel)
theorem certified2_10 : Licensed shape10 53 fees2 := license ready10 (by decide +kernel)
theorem certified3_10 : Licensed shape10 49 fees3 := license ready10 (by decide +kernel)
theorem certified4_10 : Licensed shape10 34 fees4 := license ready10 (by decide +kernel)
def shape11 : Shape := ⟨53,32,0,0⟩
def parts11 : List Block := [⟨165,10690436047374354901893120000000⟩,⟨188,6847707037271921046061056000000⟩,⟨249,3566084912250321898045440000000⟩,⟨300,595570556171983218278400000000⟩]
theorem ready11 : shape11.sound parts11 = true := by decide +kernel
theorem certified1_11 : Licensed shape11 52 fees1 := license ready11 (by decide +kernel)
theorem certified2_11 : Licensed shape11 53 fees2 := license ready11 (by decide +kernel)
theorem certified3_11 : Licensed shape11 49 fees3 := license ready11 (by decide +kernel)
theorem certified4_11 : Licensed shape11 34 fees4 := license ready11 (by decide +kernel)
def shape12 : Shape := ⟨35,34,0,0⟩
def parts12 : List Block := [⟨163,10679866056148687134916608000000⟩,⟨178,6788091025350851309862912000000⟩,⟨253,3848320289879466184802304000000⟩,⟨255,525155211867577767690240000000⟩]
theorem ready12 : shape12.sound parts12 = true := by decide +kernel
theorem certified1_12 : Licensed shape12 52 fees1 := license ready12 (by decide +kernel)
theorem certified2_12 : Licensed shape12 53 fees2 := license ready12 (by decide +kernel)
theorem certified3_12 : Licensed shape12 49 fees3 := license ready12 (by decide +kernel)
theorem certified4_12 : Licensed shape12 34 fees4 := license ready12 (by decide +kernel)
def shape13 : Shape := ⟨0,38,0,0⟩
def parts13 : List Block := [⟨160,10671696401936206151024640000000⟩,⟨169,6771547119685205668921344000000⟩,⟨234,3766858726409690131464192000000⟩,⟨197,415157342939561461284864000000⟩]
theorem ready13 : shape13.sound parts13 = true := by decide +kernel
theorem certified1_13 : Licensed shape13 52 fees1 := license ready13 (by decide +kernel)
theorem certified2_13 : Licensed shape13 53 fees2 := license ready13 (by decide +kernel)
theorem certified3_13 : Licensed shape13 49 fees3 := license ready13 (by decide +kernel)
theorem certified4_13 : Licensed shape13 34 fees4 := license ready13 (by decide +kernel)
def shape14 : Shape := ⟨6,1,0,0⟩
def parts14 : List Block := [⟨192,15428967287483462854901760000000⟩,⟨116,9115186657335121818943488000000⟩,⟨76,5888648741794220451299328000000⟩,⟨86,6584532441300645093310464000000⟩,⟨7,532282877398555281063936000000⟩,⟨56,4238444751917157502156800000000⟩,⟨22,1655497872969653385953280000000⟩,⟨21,1575206111961800989212672000000⟩,⟨181,13374134742604393268379648000000⟩,⟨11,801159025945164594020352000000⟩,⟨47,3408242921495779520544768000000⟩,⟨7,505545532403155860455424000000⟩,⟨7,505016440140256965033984000000⟩,⟨131,9352960155906071819452416000000⟩,⟨2,141357309046945236910080000000⟩,⟨67,4710668311217845427503104000000⟩,⟨120,8317318705972549213224960000000⟩,⟨3,205974085308276346454016000000⟩,⟨141,9574106820542625780596736000000⟩,⟨51,3411787544618673320755200000000⟩,⟨25,1662583988516847585067008000000⟩,⟨16,1060656501811963811069952000000⟩,⟨22,1454083620381828513792000000000⟩,⟨109,7130892481998401581350912000000⟩,⟨20,1295216829893956369121280000000⟩,⟨43,2770929383973296483598336000000⟩,⟨55,3516874728632778381852672000000⟩,⟨31,1968778065448182947512320000000⟩,⟨8,506500300057363076874240000000⟩,⟨8,505856788377036342165504000000⟩,⟨40,2519648553262890363125760000000⟩,⟨7,439288275929849969246208000000⟩,⟨1,62717811804560014442496000000⟩,⟨32,2001628709566229728198656000000⟩,⟨32,1991419319681568479379456000000⟩,⟨32,1981241407581495566008320000000⟩,⟨48,2952847270877964691046400000000⟩,⟨32,1955934041411076772331520000000⟩,⟨15,913374335284288025001984000000⟩,⟨1,60815191895893420277760000000⟩,⟨25,1517139459508069028855808000000⟩,⟨49,2955858371521281820459008000000⟩,⟨49,2932453372458368906035200000000⟩,⟨49,2909168090617226408755200000000⟩,⟨8,472761978397193618325504000000⟩,⟨11,649037871593006856929280000000⟩,⟨23,1353319301739643379122176000000⟩,⟨50,2924464849296307008307200000000⟩,⟨8,465691898771145479946240000000⟩,⟨25,1451344405668424829632512000000⟩,⟨33,1906656176968842259464192000000⟩,⟨42,2411685998300315185053696000000⟩,⟨11,628868296098974835671040000000⟩,⟨65,3692742048243122050695168000000⟩,⟨51,2869579307353063165526016000000⟩,⟨51,2845273857474476727336960000000⟩,⟨25,1385897967505045148663808000000⟩,⟨9,497505916573784065179648000000⟩,⟨18,992756901806741315911680000000⟩,⟨34,1867034604273612910755840000000⟩,⟨9,492427871635350447194112000000⟩,⟨69,3750560915526715546533888000000⟩,⟨52,2797716504804290238873600000000⟩,⟨1,53558894377392943398912000000⟩,⟨79,4202624575963959172005888000000⟩,⟨8,422433733845402318274560000000⟩,⟨105,5491118414111517676929024000000⟩,⟨2,103634778874790718996480000000⟩,⟨135,6913235355597789578919936000000⟩,⟨36,1816358930433376274350080000000⟩,⟨19,954049972249410681176064000000⟩,⟨146,7226231469792412036497408000000⟩,⟨46,2238577590719624753184768000000⟩,⟨84,4041081446605789905027072000000⟩,⟨28,1333673634198194890997760000000⟩,⟨80,3773952224997588043038720000000⟩,⟨129,5972410353787259312406528000000⟩,⟨63,2866503931047401152315392000000⟩,⟨92,4127359918432166778765312000000⟩,⟨100,4408010590989817951027200000000⟩,⟨192,8238016491374230697410560000000⟩,⟨66,2764250044905402259734528000000⟩,⟨126,5182542697596681170976768000000⟩,⟨59,2384428850919649734819840000000⟩,⟨133,5277210923696578258010112000000⟩,⟨192,7382498099527349446901760000000⟩,⟨192,7109308229046132856061952000000⟩,⟨16,580295995753991019429888000000⟩,⟨176,6261714679229272264015872000000⟩,⟨115,3972506036968142016086016000000⟩,⟨45,1529193779709741620527104000000⟩,⟨32,1078846132471542155575296000000⟩,⟨192,6324854563355305445425152000000⟩,⟨192,6074877029411587306291200000000⟩,⟨192,5830553859128956437921792000000⟩,⟨192,5591825564318097903452160000000⟩,⟨3,85508723035313734680576000000⟩,⟨189,5273123933754383031336960000000⟩,⟨192,5130915648354438088753152000000⟩,⟨192,4908615050823006934794240000000⟩,⟨165,4044815758699796845559808000000⟩,⟨27,646855617306291521716224000000⟩,⟨192,4480025135714367449333760000000⟩,⟨192,4273616841758529244102656000000⟩,⟨192,4072387005949258814717952000000⟩,⟨192,3876276140097241224314880000000⟩,⟨192,3685224756013161536028672000000⟩,⟨192,3499173365507704812994560000000⟩,⟨192,3318062480391556118347776000000⟩,⟨192,3141832612475400515223552000000⟩,⟨192,2970424273569923066757120000000⟩,⟨192,2803777975485808836083712000000⟩,⟨192,2641834230033742886338560000000⟩,⟨69,910746655197622047866880000000⟩,⟨123,1573786893826788232790016000000⟩,⟨192,2331816444268496082173952000000⟩,⟨192,2183623427576685354024960000000⟩,⟨192,2039895010759663159345152000000⟩,⟨147,1467395478779216987160576000000⟩,⟨45,433176226848897574109184000000⟩,⟨192,1765594023992724622934016000000⟩,⟨192,1634902477664178407473152000000⟩,⟨192,1508437578453160978022400000000⟩,⟨192,1386139838170357397716992000000⟩,⟨192,1267949768626452729692160000000⟩,⟨192,1153807881632132037083136000000⟩,⟨192,1043654688998080383025152000000⟩,⟨192,937430702534982830653440000000⟩,⟨192,835076434053524443103232000000⟩,⟨192,736532395364390283509760000000⟩,⟨192,888949462944125458317312000000⟩,⟨192,1048679984157641939091456000000⟩,⟨192,838512670457577439494144000000⟩,⟨192,658499784720824175427584000000⟩,⟨192,506305063512468262748160000000⟩,⟨192,379592243397595817312256000000⟩,⟨192,276025060941292954976256000000⟩,⟨192,193267252708645791596544000000⟩,⟨192,128982555264740443029504000000⟩,⟨192,80834705174663025131520000000⟩,⟨192,46487439003499653758976000000⟩,⟨192,23604493316336444768256000000⟩,⟨192,9849604678259514015744000000⟩,⟨192,2886509654354977357824000000⟩,⟨192,378944809708950650880000000⟩,⟨78,2673969712933109760000000⟩]
theorem ready14 : shape14.sound parts14 = true := by decide +kernel
theorem certified1_14 : Licensed shape14 3 fees1 := license ready14 (by decide +kernel)
theorem certified2_14 : Licensed shape14 3 fees2 := license ready14 (by decide +kernel)
theorem certified3_14 : Licensed shape14 3 fees3 := license ready14 (by decide +kernel)
theorem certified4_14 : Licensed shape14 3 fees4 := license ready14 (by decide +kernel)
def shape15 : Shape := ⟨4,1,0,8⟩
def parts15 : List Block := [⟨192,15426658947804492255020974080000⟩,⟨113,8878305026084417790887854080000⟩,⟨79,6119748763909640411928330240000⟩,⟨82,6277000450568919740779069440000⟩,⟨7,532319484377637362616238080000⟩,⟨57,4314052124442378976816005120000⟩,⟨21,1580202532909964902166691840000⟩,⟨25,1874761684035476337855037440000⟩,⟨177,13075158003200036334930493440000⟩,⟨15,1092226002924671979025858560000⟩,⟨43,3117462414630872199124746240000⟩,⟨8,577774053939821864642150400000⟩,⟨7,504980268143882818470543360000⟩,⟨133,9494195347806715679995330560000⟩,⟨1,70663334417598928807526400000⟩,⟨67,4710324905963630166131343360000⟩,⟨120,8317679961590816677216911360000⟩,⟨5,343284927070901915560181760000⟩,⟨141,9573646572026166477056901120000⟩,⟨51,3412260681280917148296806400000⟩,⟨27,1795713143826801812750991360000⟩,⟨16,1060615495837572364715950080000⟩,⟨23,1520068411140295071207260160000⟩,⟨110,7195880668354980244598292480000⟩,⟨16,1036531036222031705265930240000⟩,⟨48,3094240068548154317891174400000⟩,⟨56,3580973014932494112215531520000⟩,⟨33,2095683489973901594198016000000⟩,⟨8,506426766220050130678579200000⟩,⟨8,505796846328615171037593600000⟩,⟨39,2456755915518092860973383680000⟩,⟨1,62799800919253018544701440000⟩,⟨8,502029491957883829766062080000⟩,⟨33,2064260318990888722067619840000⟩,⟨33,2053655400006047611669708800000⟩,⟨32,1981327896417798831829155840000⟩,⟨50,3076017035660411900225126400000⟩,⟨33,2016995302368420913081221120000⟩,⟨2,121906686352008072438743040000⟩,⟨15,913082081924574243575562240000⟩,⟨25,1517021161686462453952020480000⟩,⟨50,3016195403459715680462438400000⟩,⟨51,3052120887767488625710202880000⟩,⟨50,2968491568033226480969318400000⟩,⟨1,59128627185757761023508480000⟩,⟨8,472707948679249926849822720000⟩,⟨34,2002337239565327469694156800000⟩,⟨51,2983328377206538419398246400000⟩,⟨9,523962933291933698194145280000⟩,⟨26,1509470061202173696532807680000⟩,⟨35,2022139290097672755609600000000⟩,⟨29,1666957965127860768567459840000⟩,⟨14,801982515509324777190850560000⟩,⟨79,4491991507073422718565089280000⟩,⟨52,2925884588484290362579353600000⟩,⟨47,2623610738716762618755809280000⟩,⟨7,389058964017800992724090880000⟩,⟨36,1993953353313196785779343360000⟩,⟨18,992647334035075076637327360000⟩,⟨36,1976666882076731134889164800000⟩,⟨8,437700921153193620209664000000⟩,⟨73,3967962450319005754251018240000⟩,⟨14,755632431026427818315612160000⟩,⟨41,2203076399891743578335477760000⟩,⟨82,4362337925985858504747909120000⟩,⟨10,528017417462580172742983680000⟩,⟨59,3097817872623122906913177600000⟩,⟨52,2705613988954797516033884160000⟩,⟨140,7170624883488862811974533120000⟩,⟨2,101245383768055010269593600000⟩,⟨38,1917328405490789526963486720000⟩,⟨152,7549904838992471652866457600000⟩,⟨23,1125923492144683410330746880000⟩,⟨138,6665620946721918903425433600000⟩,⟨30,1428812018007056773247139840000⟩,⟨1,47501789656014773865676800000⟩,⟨192,8974267930696716052542259200000⟩,⟨29,1330401717973491528216084480000⟩,⟨163,7357197006471515549498081280000⟩,⟨3,133507185609610270510940160000⟩,⟨189,8274235326132082578837995520000⟩,⟨192,8134592016828500880780165120000⟩,⟨7,291499300658841256997683200000⟩,⟨185,7576541503562899028713144320000⟩,⟨15,603656697376831386581729280000⟩,⟨177,7004326581335470391631544320000⟩,⟨192,7354314685365657672729231360000⟩,⟨192,7106931109521861884069806080000⟩,⟨26,943718270545606443561123840000⟩,⟨166,5922011206249943483854356480000⟩,⟨159,5507445547908206417915412480000⟩,⟨33,1123162005167732500400701440000⟩,⟨17,575956990976615328472104960000⟩,⟨175,5825506953550212244218839040000⟩,⟨192,6178198097586596206828584960000⟩,⟨192,5960710298968206737387028480000⟩,⟨192,5748901675659202681393643520000⟩,⟨165,4775491603474378747084800000000⟩,⟨27,767182591447330409160376320000⟩,⟨192,5341930664292432879707750400000⟩,⟨192,5146574731582662169916866560000⟩,⟨192,4956510884878266945377402880000⟩,⟨192,4771644452539698724963614720000⟩,⟨71,1718718430044388412644392960000⟩,⟨121,2873163173157602215274741760000⟩,⟨192,4417129345774757373856972800000⟩,⟨192,4247295529442195282759516160000⟩,⟨192,4082288843663082274978529280000⟩,⟨192,3922018818170777871235153920000⟩,⟨192,3766395822973223192619909120000⟩,⟨192,3615331068352940960592691200000⟩,⟨192,3468736604867035496982773760000⟩,⟨192,3326525323347192723988807680000⟩,⟨192,3188610954899680164178821120000⟩,⟨192,3054908070905346940490219520000⟩,⟨192,2925332083019623776229785600000⟩,⟨192,2799799243172522995073679360000⟩,⟨192,2678226643568638521067438080000⟩,⟨187,2495313010917652544484802560000⟩,⟨5,65219205769493334141173760000⟩,⟨192,2446634735281802192533585920000⟩,⟨192,2336453812380946187943936000000⟩,⟨192,2229909901287498190380072960000⟩,⟨192,2126924295578960125734420480000⟩,⟨192,2027419129107415520268779520000⟩,⟨192,1931317375999529500614328320000⟩,⟨42,409994715314379195953971200000⟩,⟨150,1428548135342169597817651200000⟩,⟨192,1749020207754301727110594560000⟩,⟨192,1662674942243198228370554880000⟩,⟨192,1579433389348229825660190720000⟩,⟨192,1499222724568969647457566720000⟩,⟨192,1421970963679572422610124800000⟩,⟨192,1347606962728774480334684160000⟩,⟨192,1276060418039893750217441280000⟩,⟨192,1207261866210829762213969920000⟩,⟨192,1141142684114063646649221120000⟩,⟨192,1077635088896658134217523200000⟩,⟨192,1016672137980257555982581760000⟩,⟨192,958187729061087843377479680000⟩,⟨192,902116600109956528204677120000⟩,⟨192,848394329372252742636011520000⟩,⟨192,796957335367947219212697600000⟩,⟨192,747742876891592290845327360000⟩,⟨192,700689053012321890813870080000⟩,⟨192,655734803073851552767672320000⟩,⟨192,612819906694478410725457920000⟩,⟨192,571884983767081199075328000000⟩,⟨192,532871494459120252574760960000⟩,⟨192,495721739212637506350612480000⟩,⟨192,460378858744256495899115520000⟩,⟨192,426786834045182357085880320000⟩,⟨192,394890486381201826145894400000⟩,⟨192,364635477292683239683522560000⟩,⟨192,335968308594576534672506880000⟩,⟨192,308836322376413248455966720000⟩,⟨192,283187701002306518746398720000⟩,⟨192,258971467110951083625676800000⟩,⟨192,236137483615623281545052160000⟩,⟨192,214636453704181051325153280000⟩,⟨192,194419920839063932155985920000⟩,⟨192,175440268757293063596933120000⟩,⟨192,157650721470471185576755200000⟩,⟨192,141005343264782638393589760000⟩,⟨192,125459038700993362714951680000⟩,⟨192,110967552614450899577733120000⟩,⟨192,97487470115084390388203520000⟩,⟨192,84976216587404576922009600000⟩,⟨192,73392057690503801324175360000⟩,⟨192,62694099358056006109102080000⟩,⟨192,52842287798316734160568320000⟩,⟨192,57805481844960909758300160000⟩,⟨192,67535096025997917259038720000⟩,⟨192,50252906004547343745024000000⟩,⟨192,36306027480202506047324160000⟩,⟨192,25294809856724142768783360000⟩,⟨192,16834967558793684980858880000⟩,⟨192,10557580032013256223621120000⟩,⟨192,6109091742905672505753600000⟩,⟨192,3151312178914442304552960000⟩,⟨192,1361415848403766565928960000⟩,⟨192,431942280658538704404480000⟩,⟨192,70796025884344603115520000⟩,⟨117,1483489954269285580800000⟩]
theorem ready15 : shape15.sound parts15 = true := by decide +kernel
theorem certified1_15 : Licensed shape15 3 fees1 := license ready15 (by decide +kernel)
theorem certified2_15 : Licensed shape15 3 fees2 := license ready15 (by decide +kernel)
theorem certified3_15 : Licensed shape15 3 fees3 := license ready15 (by decide +kernel)
theorem certified4_15 : Licensed shape15 3 fees4 := license ready15 (by decide +kernel)
def shape16 : Shape := ⟨3,2,0,0⟩
def parts16 : List Block := [⟨1500,107802878676239893266432000000000⟩,⟨1500,81957275725423756050432000000000⟩,⟨1500,60332968531641090834432000000000⟩,⟨1500,42607614150123897618432000000000⟩,⟨1500,28458869636104176402432000000000⟩,⟨1500,17564392044813927186432000000000⟩,⟨1500,9601838431485149970432000000000⟩,⟨1500,4248865851349844754432000000000⟩,⟨1500,1183131359640011538432000000000⟩,⟨946,69140063391042681962496000000⟩]
theorem ready16 : shape16.sound parts16 = true := by decide +kernel
theorem certified1_16 : Licensed shape16 3 fees1 := license ready16 (by decide +kernel)
theorem certified2_16 : Licensed shape16 3 fees2 := license ready16 (by decide +kernel)
theorem certified3_16 : Licensed shape16 3 fees3 := license ready16 (by decide +kernel)
theorem certified4_16 : Licensed shape16 3 fees4 := license ready16 (by decide +kernel)
def shape17 : Shape := ⟨9,0,0,0⟩
def parts17 : List Block := [⟨1500,111002998858880201588736000000000⟩,⟨1500,88576976027981722484736000000000⟩,⟨1500,66150953197083243380736000000000⟩,⟨1500,43724930366184764276736000000000⟩,⟨1500,29885202311289083248508928000000⟩,⟨1500,6442790463251044171776000000000⟩,⟨780,89452485993813017886720000000⟩]
theorem ready17 : shape17.sound parts17 = true := by decide +kernel
theorem certified1_17 : Licensed shape17 3 fees1 := license ready17 (by decide +kernel)
theorem certified2_17 : Licensed shape17 3 fees2 := license ready17 (by decide +kernel)
theorem certified3_17 : Licensed shape17 3 fees3 := license ready17 (by decide +kernel)
theorem certified4_17 : Licensed shape17 3 fees4 := license ready17 (by decide +kernel)
def shape18 : Shape := ⟨0,0,0,31⟩
def parts18 : List Block := [⟨192,15475527982006704033906032640000⟩,⟨192,15139123733968736248355880960000⟩,⟨7,545591274405803411326894080000⟩,⟨185,14257128211524965051478835200000⟩,⟨15,1142295044607250113547468800000⟩,⟨9,684391467443926334381752320000⟩,⟨70,5297812603073393491397836800000⟩,⟨26,1956370281375379833826836480000⟩,⟨72,5385445841392850904101683200000⟩,⟨172,12673741206477628743674757120000⟩,⟨20,1456169783377204148030668800000⟩,⟨50,3624454747232440610291712000000⟩,⟨9,649979021172464297725132800000⟩,⟨8,577138592581182950804029440000⟩,⟨125,8941934380830777247334400000000⟩,⟨32,2266211821743563982986280960000⟩,⟨79,5554699464184998947696148480000⟩,⟨81,5636191207850334389922693120000⟩,⟨58,3999006146170967179823677440000⟩,⟨134,9121692099569962355231293440000⟩,⟨32,2154077072397574721136230400000⟩,⟨87,5809158634820040923645214720000⟩,⟨18,1193271245909059417366855680000⟩,⟨26,1718394207690100864871301120000⟩,⟨29,1909392836886185822485217280000⟩,⟨93,6071456063527043102244864000000⟩,⟨70,4517851907549166423500390400000⟩,⟨29,1858581778588784438209413120000⟩,⟨32,2041942323051585459286179840000⟩,⟨35,2222674709326589857038336000000⟩,⟨8,506470339087095968075612160000⟩,⟨9,569081026954349486014464000000⟩,⟨44,2771533519113726435805102080000⟩,⟨8,502017071046662800775577600000⟩,⟨35,2189457710008604756685619200000⟩,⟨21,1308308803038411414723624960000⟩,⟨14,869970109122794510112522240000⟩,⟨35,2167100114313807092986675200000⟩,⟨52,3199049605975765511503872000000⟩,⟨35,2139312816807415710960844800000⟩,⟨18,1095865133073847065398476800000⟩,⟨26,1577696489150349689805864960000⟩,⟨12,726086985145078812086108160000⟩,⟨40,2410799379249886011614822400000⟩,⟨53,3171819261346985152252477440000⟩,⟨52,3087060865417987173171855360000⟩,⟨9,531794032664984892596551680000⟩,⟨34,2002328902445223026023464960000⟩,⟨4,234874564426024351645040640000⟩,⟨49,2865363888500555545891307520000⟩,⟨9,523909558101595022622720000000⟩,⟨26,1509364376267637483365990400000⟩,⟨35,2022095136521833674139238400000⟩,⟨43,2468984764469609664137134080000⟩,⟨30,1712555033651891431597670400000⟩,⟨49,2779510721032532517287362560000⟩,⟨52,2925721154444916685744373760000⟩,⟨52,2901045669237270611196641280000⟩,⟨35,1938733244002659528061747200000⟩,⟨4,220857720757775693913784320000⟩,⟨14,771852203445053905993728000000⟩,⟨35,1921805350119455582689689600000⟩,⟨8,437700199839750991081635840000⟩,⟨70,3804963999109332346699776000000⟩,⟨52,2797598442789831298669608960000⟩,⟨13,695544066133763125519319040000⟩,⟨66,3507433413442295440378429440000⟩,⟨9,475206501683988846638530560000⟩,⟨104,5437653403100076121380618240000⟩,⟨13,672766695172859056706027520000⟩,⟨118,6036120170544658349709066240000⟩,⟨35,1765940968704294727188480000000⟩,⟨39,1954594626112298602655907840000⟩,⟨118,5829371726437990648173035520000⟩,⟨74,3590879790885293245830266880000⟩,⟨48,2302499715574888507008614400000⟩,⟨26,1238408567545216164774543360000⟩,⟨118,5542938986165211436669992960000⟩,⟨74,3411252479188804587769036800000⟩,⟨118,5336190542058543735133962240000⟩,⟨22,980829636552393206075228160000⟩,⟨170,7430209136656987331277619200000⟩,⟨143,6045891867570185781525872640000⟩,⟨49,2028742657601226970276823040000⟩,⟨108,4394148022345359610879672320000⟩,⟨84,3344082254788085355372871680000⟩,⟨192,7401826029095477180702392320000⟩,⟨160,5911212890328338925512294400000⟩,⟨32,1154208890729170469639946240000⟩,⟨192,6729017533019541609602088960000⟩,⟨3,102471675793949392085975040000⟩,⟨35,1189434394002726398951424000000⟩,⟨154,5100707215184898033014538240000⟩,⟨192,6056209036943606038501785600000⟩,⟨192,5719804788905638252951633920000⟩,⟨46,1320416640675313622828974080000⟩,⟨146,4062983900192356844572508160000⟩,⟨192,5046996292829702681851330560000⟩,⟨151,3732932506304348616366489600000⟩,⟨41,977659538487386279934689280000⟩,⟨192,4374187796753767110751027200000⟩,⟨192,4037783548715799325200875520000⟩,⟨192,3701379300677831539650723840000⟩,⟨192,3364975052639863754100572160000⟩,⟨192,3028570804601895968550420480000⟩,⟨192,2692166556563928183000268800000⟩,⟨10,131000203398556712455372800000⟩,⟨182,2224762105127403684994744320000⟩,⟨185,1951644424347278692378214400000⟩,⟨7,67713636140713919521751040000⟩,⟨192,1682953812450024826349813760000⟩,⟨192,1346549564412057040799662080000⟩,⟨192,1010145316374089255249510400000⟩,⟨192,673741068336121469699358720000⟩,⟨192,337336820298153684149207040000⟩,⟨97,42517111507395799355228160000⟩]
theorem ready18 : shape18.sound parts18 = true := by decide +kernel
theorem certified1_18 : Licensed shape18 3 fees1 := license ready18 (by decide +kernel)
theorem certified2_18 : Licensed shape18 3 fees2 := license ready18 (by decide +kernel)
theorem certified3_18 : Licensed shape18 3 fees3 := license ready18 (by decide +kernel)
theorem certified4_18 : Licensed shape18 3 fees4 := license ready18 (by decide +kernel)
def shape19 : Shape := ⟨0,0,35001,0⟩
def parts19 : List Block := [⟨3,238962427358725413495845683200⟩,⟨2,154737831679299663631928524800⟩,⟨1,75997779871694648206373683200⟩,⟨3,222508795743263210180758732800⟩,⟨1,72341417290480825247465472000⟩,⟨1,71427326645177369507738419200⟩,⟨1,70513235999873913768011366400⟩,⟨2,138284200063837460316841574400⟩,⟨1,67770964063963546548830208000⟩,⟨1,66856873418660090809103155200⟩,⟨2,130971474901409814399025152000⟩,⟨1,64114601482749723589921996800⟩,⟨1,63200510837446267850194944000⟩,⟨1,62286420192142812110467891200⟩,⟨1,61372329546839356370740838400⟩,⟨1,60458238901535900631013785600⟩,⟨1,59544148256232444891286732800⟩,⟨1,58630057610928989151559680000⟩,⟨1,57715966965625533411832627200⟩,⟨1,56801876320322077672105574400⟩,⟨1,55887785675018621932378521600⟩,⟨1,54973695029715166192651468800⟩,⟨1,54059604384411710452924416000⟩,⟨1,53145513739108254713197363200⟩,⟨1,52231423093804798973470310400⟩,⟨1,51317332448501343233743257600⟩,⟨1,50403241803197887494016204800⟩,⟨1,49489151157894431754289152000⟩,⟨1,48575060512590976014562099200⟩,⟨1,47660969867287520274835046400⟩,⟨2,92579667798664673330488934400⟩,⟨1,44918697931377153055653888000⟩,⟨3,129271549922310724728599347200⟩,⟨2,81610580055023204453764300800⟩,⟨4,152252072366404940030803968000⟩,⟨2,70641492311381735577039667200⟩,⟨1,33949610187735684178929254400⟩,⟨5,156036691259126584798740480000⟩,⟨5,133184425126540191305564160000⟩,⟨12,226405374482743973681194598400⟩,⟨4,46217557511204074222465843200⟩,⟨11,51685804918276105584299212800⟩]
theorem ready19 : shape19.sound parts19 = true := by decide +kernel
theorem certified1_19 : Licensed shape19 3 fees1 := license ready19 (by decide +kernel)
theorem certified2_19 : Licensed shape19 3 fees2 := license ready19 (by decide +kernel)
theorem certified3_19 : Licensed shape19 3 fees3 := license ready19 (by decide +kernel)
theorem certified4_19 : Licensed shape19 3 fees4 := license ready19 (by decide +kernel)
def shape20 : Shape := ⟨5,1,0,1⟩
def parts20 : List Block := [⟨192,15443941564804287110593904640000⟩,⟨139,10933453385679270253724467200000⟩,⟨53,4114786427900022712637030400000⟩,⟨121,9283289332588321478092554240000⟩,⟨8,608366832329160009683435520000⟩,⟨62,4692245774019372087204741120000⟩,⟨1,75351663258408990938234880000⟩,⟨21,1580043302110085181485875200000⟩,⟨171,12696878190291734434338570240000⟩,⟨47,3437375568907703805939548160000⟩,⟨63,4572391564387444363556290560000⟩,⟨7,505569635066510599374766080000⟩,⟨8,577186179397967507509739520000⟩,⟨67,4808659233233090732029378560000⟩,⟨77,5470866764455077454404648960000⟩,⟨72,5062262026194843127063511040000⟩,⟨43,2998845709155916240312074240000⟩,⟨87,6011870467315350235258552320000⟩,⟨105,7157366948407840084556513280000⟩,⟨51,3437923194886058427558297600000⟩,⟨82,5475230616103890999216537600000⟩,⟨18,1193270936033389487004057600000⟩,⟨24,1586225556900482559179489280000⟩,⟨17,1120259726747096479208570880000⟩,⟨101,6599251896511787022172815360000⟩,⟨68,4388969267222098405832294400000⟩,⟨23,1474710417885403926257172480000⟩,⟨37,2362021734436663028530544640000⟩,⟨34,2159289967875573833308569600000⟩,⟨9,569781355083536081729617920000⟩,⟨9,569036093655815023121694720000⟩,⟨42,2645601458999612830091182080000⟩,⟨9,564797153094203421974200320000⟩,⟨35,2189365622618824797318512640000⟩,⟨17,1059348054818474331226767360000⟩,⟨17,1056706650618100907285053440000⟩,⟨36,2229013803778785840717987840000⟩,⟨52,3198858668150042611607961600000⟩,⟨36,2200232220905348672603258880000⟩,⟨17,1034925528782610843897692160000⟩,⟨27,1638356532184295004453765120000⟩,⟨7,423685710200504057691340800000⟩,⟨45,2713207150007476497792368640000⟩,⟨54,3231935496434822700947374080000⟩,⟨54,3205979608263125486439628800000⟩,⟨9,531813991386278530388459520000⟩,⟨30,1767547999741197104309698560000⟩,⟨6,352556174328991334828605440000⟩,⟨55,3217001569409184590946631680000⟩,⟨8,465714081579861864075755520000⟩,⟨28,1625586108877146419470172160000⟩,⟨36,2079975650850559840363315200000⟩,⟨46,2641329972626407833129615360000⟩,⟨13,743133053696974987869388800000⟩,⟨70,3976394096025875538518999040000⟩,⟨55,3094742338331767251110461440000⟩,⟨56,3124432192833193946162135040000⟩,⟨11,610587496228446419177963520000⟩,⟨27,1494365820428014506163077120000⟩,⟨19,1047884314760039252546519040000⟩,⟨37,2031867143258458695292846080000⟩,⟨10,547171129025707672073502720000⟩,⟨76,4131055268083201896401633280000⟩,⟨23,1240659153662991900326461440000⟩,⟨35,1879508710696602530545827840000⟩,⟨86,4575080626161400892898017280000⟩,⟨10,528024007164676441097502720000⟩,⟨61,3203163567023013245487513600000⟩,⟨55,2862019039239959438567669760000⟩,⟨137,7022399646984464399691939840000⟩,⟨11,557290269190484596728299520000⟩,⟨40,2018343337774267558430638080000⟩,⟨141,7013235000157286259726581760000⟩,⟨41,2009880734166951290441072640000⟩,⟨143,6907437004511997557523578880000⟩,⟨8,381749522471149485104824320000⟩,⟨23,1094785469484856368098181120000⟩,⟨169,7920169901279437903649832960000⟩,⟨61,2805568934816820021402009600000⟩,⟨131,5930904858647626074229309440000⟩,⟨41,1830053413282460347669708800000⟩,⟨151,6633510108512042507533516800000⟩,⟨192,8196165683342542786721218560000⟩,⟨53,2216120684550184160628572160000⟩,⟨139,5718100856190589151587860480000⟩,⟨67,2708057681151129544082227200000⟩,⟨125,4969614810514401495411425280000⟩,⟨192,7426460068837281762131312640000⟩,⟨192,7180525940020620459481497600000⟩,⟨85,3101700546735755572504166400000⟩,⟨107,3838111361288515724165775360000⟩,⟨192,6704259910701087624596029440000⟩,⟨27,924189322616324224269189120000⟩,⟨52,1767129757518995589786992640000⟩,⟨113,3782492940812732165876613120000⟩,⟨192,6248410446706276085126922240000⟩,⟨192,6027997530961000848398745600000⟩,⟨192,5812515751741596363742248960000⟩,⟨192,5601907722121561910925066240000⟩,⟨26,742664963989075328744325120000⟩,⟨166,4653451226229450626744156160000⟩,⟨192,5195084039194246148747427840000⟩,⟨192,4998754287254609327790489600000⟩,⟨192,4807070087649631515479900160000⟩,⟨101,2453334930993958690872360960000⟩,⟨91,2166639797679499229579182080000⟩,⟨192,4437411633664362937114951680000⟩,⟨192,4259324361004750145653309440000⟩,⟨192,4085656604121152312023449600000⟩,⟨192,3916352191484231387955855360000⟩,⟨192,3751355086608778510954659840000⟩,⟨192,3590609388053714004297646080000⟩,⟨192,3434059329422087377036247040000⟩,⟨192,3281649279361077323995545600000⟩,⟨192,3133323741561991725774274560000⟩,⟨192,2989027354760267648744816640000⟩,⟨192,2848704892735471345053204480000⟩,⟨192,2712301264311298252619120640000⟩,⟨192,2579761513355572995135897600000⟩,⟨13,169976311720049913460162560000⟩,⟨179,2281054507060199468610355200000⟩,⟨192,2326054494541410408663613440000⟩,⟨192,2204777989639268255929466880000⟩,⟨192,2087146888118164290656010240000⟩,⟨192,1973106909066569065404825600000⟩,⟨93,915782125253849420904529920000⟩,⟨99,946821781363232897606615040000⟩,⟨192,1755583869946432974083850240000⟩,⟨192,1651992923275479142005473280000⟩,⟨192,1551777325869208117932195840000⟩,⟨192,1454883472036736383293849600000⟩,⟨192,1361257891131309605293916160000⟩,⟨192,1270847247550302636909527040000⟩,⟨192,1183598340735219516891463680000⟩,⟨192,1099458105171693469764157440000⟩,⟨192,1018373610389486905825689600000⟩,⟨192,940292060962491421147791360000⟩,⟨192,865160796508727797575843840000⟩,⟨192,792927291690346002728878080000⟩,⟨192,723539156213625189999575040000⟩,⟨192,656944134828973698554265600000⟩,⟨192,593090107330929053332930560000⟩,⟨192,531925088558157965049200640000⟩,⟨192,473397228393456330190356480000⟩,⟨192,417454811763749231017328640000⟩,⟨192,367570167245310136815452160000⟩,⟨192,609843329137645695003525120000⟩,⟨192,489513257868897232339599360000⟩,⟨192,386207249163718935262003200000⟩,⟨192,298611688705832565882224640000⟩,⟨192,225416713404770602246471680000⟩,⟨192,165316211395876238335672320000⟩,⟨192,117007822040303384065474560000⟩,⟨192,79192935925016665286246400000⟩,⟨192,50576694862791423783075840000⟩,⟨192,29867991892213717275770880000⟩,⟨192,15779471277680319418859520000⟩,⟨192,7027528509398719801589760000⟩,⟨192,2332310303387123947929600000⟩,⟨192,417714601474453316567040000⟩,⟨132,11884562223561721774080000⟩]
theorem ready20 : shape20.sound parts20 = true := by decide +kernel
theorem certified1_20 : Licensed shape20 3 fees1 := license ready20 (by decide +kernel)
theorem certified2_20 : Licensed shape20 3 fees2 := license ready20 (by decide +kernel)
theorem certified3_20 : Licensed shape20 3 fees3 := license ready20 (by decide +kernel)
theorem certified4_20 : Licensed shape20 3 fees4 := license ready20 (by decide +kernel)
def shape21 : Shape := ⟨4,1,326,0⟩
def parts21 : List Block := [⟨192,15314244568233919158355388006400⟩,⟨9,701870375101888722121850880000⟩,⟨105,8084303549598653964621014630400⟩,⟨5,380212668855450427124809728000⟩,⟨37,2800214569261303968465027072000⟩,⟨14,1053430367253372491445986918400⟩,⟨22,1648637130569534187337403596800⟩,⟨110,8120297866077459502063445606400⟩,⟨38,2758011453498373550600984985600⟩,⟨5,361109037946825676116367769600⟩,⟨5,360689322469551108387884236800⟩,⟨34,2441718895666893853335434035200⟩,⟨53,3768197382100851661238737305600⟩,⟨44,3093366113697618818691327590400⟩,⟨78,5406485337638810666605530316800⟩,⟨17,1165325973397097785386939187200⟩,⟨78,5287654516989143266571766988800⟩,⟨51,3405204806686163829129845145600⟩,⟨10,662890600042762172086576742400⟩,⟨15,991397148565535971770315571200⟩,⟨38,2495825813234251737474387148800⟩,⟨34,2214089072424834936542724096000⟩,⟨41,2646186989220169788757023129600⟩,⟨36,2302199669659151131971040051200⟩,⟨22,1397156088954104036656821043200⟩,⟨5,316506021172609797885159014400⟩,⟨5,316130251810467737235161088000⟩,⟨26,1637755000339880872961468006400⟩,⟨6,376490473414299658642902220800⟩,⟨17,1063769813873914863102905548800⟩,⟨3,187274237141550103306960896000⟩,⟨22,1369193446611217445410661990400⟩,⟨21,1300181456102010307082492313600⟩,⟨32,1968560651850286627767346790400⟩,⟨21,1283587541979016508235133747200⟩,⟨11,669742006134239748927966412800⟩,⟨16,970977786956939502635109580800⟩,⟨33,1990722328543671783917145292800⟩,⟨32,1915127998264158361832757657600⟩,⟨1,59604446273978587152384000000⟩,⟨32,1899708469178290384120263475200⟩,⟨6,354537202700829483856782950400⟩,⟨21,1236771866676751522697104588800⟩,⟨34,1988878607282331302163893452800⟩,⟨5,291075976788520472952097996800⟩,⟨17,986981654286218258520735744000⟩,⟨22,1271122908818497527460803379200⟩,⟨28,1607802790509113380212886732800⟩,⟨27,1539827611016243113023543705600⟩,⟨24,1360077849777378375069165158400⟩,⟨34,1912890827518186280833253376000⟩,⟨34,1896693090760470441423509913600⟩,⟨23,1273920288710401209249261158400⟩,⟨11,606666291847800851731238092800⟩,⟨23,1263076263028573460066716876800⟩,⟨6,328295834841840968503001088000⟩,⟨37,2013540179168058159794946048000⟩,⟨9,486941434190976808925960601600⟩,⟨36,1936692986686927361633746944000⟩,⟨52,2766357574700610383657828352000⟩,⟨6,316843327059323692972179456000⟩,⟨72,3764443116310022232327861043200⟩,⟨17,878728796489116424693219328000⟩,⟨73,3729931068525832052349507993600⟩,⟨24,1210983721325482182716384870400⟩,⟨95,4720009884958515211773699686400⟩,⟨16,783496449990888854289304780800⟩,⟨88,4250880369587206821801767731200⟩,⟨19,904934812849711976525384908800⟩,⟨69,3248282107351759757411863756800⟩,⟨72,3326477439535508324002155724800⟩,⟨105,4737353017570144939295834112000⟩,⟨15,665867807056905072208301260800⟩,⟨192,8286925119583237271261282304000⟩,⟨35,1464091210117051373483930419200⟩,⟨126,5154344393265389402617046630400⟩,⟨31,1240528612091665995438568243200⟩,⟨192,7445508499075736896845801062400⟩,⟨142,5248958704273395550614690201600⟩,⟨50,1797295251163369663328550912000⟩,⟨150,5236061349794433938289524736000⟩,⟨31,1053392537649869028076761907200⟩,⟨11,371445719969593829487240806400⟩,⟨192,6289147515671904221856792576000⟩,⟨192,5930702778683627577491639500800⟩,⟨161,4706337911381452982763572428800⟩,⟨31,878935621348521471791569305600⟩,⟨192,5252570951899919951102843289600⟩,⟨192,4932309248090506671448758681600⟩,⟨102,2494210370072395925902550630400⟩,⟨90,2129995300934448800262822297600⟩,⟨192,4327980508162111732083641548800⟩,⟨192,4043357084877552812292990566400⟩,⟨192,3770061764282480596141316505600⟩,⟨192,3507823947314275219234986393600⟩,⟨192,3256376072718384323438837760000⟩,⟨192,3015453617048323056876178636800⟩,⟨192,2784795094665674073928787558400⟩,⟨148,1995502876719189481228153651200⟩,⟨44,568639181020898054008759910400⟩,⟨192,2353239096249281107699276185600⟩,⟨192,2151833837979039964473065472000⟩,⟨192,1959676948523216784973941964800⟩,⟨3,29143970428266747795131596800⟩,⟨189,1747378160855465007080905113600⟩,⟨192,1602126127470572566111951257600⟩,⟨192,1436248716101794416872757657600⟩,⟨192,1278652714003520011607998464000⟩,⟨192,1129103975809939561025686732800⟩,⟨192,987371393963310782092306022400⟩,⟨192,853226898713958898032810393600⟩,⟨192,726445458120276638330624409600⟩,⟨192,606805078048724238727643136000⟩,⟨192,494086802173829441224232140800⟩,⟨192,388074711978187494079227494400⟩,⟨192,288555926752461151809935769600⟩,⟨192,195320603595380675192134041600⟩,⟨192,108161937413743831260069888000⟩,⟨162,27802832601819339174680985600⟩]
theorem ready21 : shape21.sound parts21 = true := by decide +kernel
theorem certified1_21 : Licensed shape21 3 fees1 := license ready21 (by decide +kernel)
theorem certified2_21 : Licensed shape21 3 fees2 := license ready21 (by decide +kernel)
theorem certified3_21 : Licensed shape21 3 fees3 := license ready21 (by decide +kernel)
theorem certified4_21 : Licensed shape21 3 fees4 := license ready21 (by decide +kernel)
def shape22 : Shape := ⟨1,2,65,0⟩
def parts22 : List Block := [⟨1500,108307790221969358291042304000000⟩,⟨1500,83186595369275372421218304000000⟩,⟨1500,61916208261232732471394304000000⟩,⟨1500,44249579892588830441570304000000⟩,⟨1500,29939661258091058331746304000000⟩,⟨1500,18739403352486808141922304000000⟩,⟨1500,10401757170523471872098304000000⟩,⟨1500,4679673706948441522274304000000⟩,⟨1500,1326103956509109092450304000000⟩,⟨946,78764605335836717003046912000⟩]
theorem ready22 : shape22.sound parts22 = true := by decide +kernel
theorem certified1_22 : Licensed shape22 3 fees1 := license ready22 (by decide +kernel)
theorem certified2_22 : Licensed shape22 3 fees2 := license ready22 (by decide +kernel)
theorem certified3_22 : Licensed shape22 3 fees3 := license ready22 (by decide +kernel)
theorem certified4_22 : Licensed shape22 3 fees4 := license ready22 (by decide +kernel)
def shape23 : Shape := ⟨1,2,54,1⟩
def parts23 : List Block := [⟨1500,108305746682828197835804029747200⟩,⟨1500,83197627935895038134963581747200⟩,⟨1500,61953208236941668696395133747200⟩,⟨1500,44311880983882541488098685747200⟩,⟨1500,30017488433997484478074237747200⟩,⟨1500,18818321703931701634321789747200⟩,⟨1500,10467120769695772924841341747200⟩,⟨1500,4721074466665654317632893747200⟩,⟨1500,1341820489582677780696445747200⟩,⟨946,79934854003350280182152036352⟩]
theorem ready23 : shape23.sound parts23 = true := by decide +kernel
theorem certified1_23 : Licensed shape23 3 fees1 := license ready23 (by decide +kernel)
theorem certified2_23 : Licensed shape23 3 fees2 := license ready23 (by decide +kernel)
theorem certified3_23 : Licensed shape23 3 fees3 := license ready23 (by decide +kernel)
theorem certified4_23 : Licensed shape23 3 fees4 := license ready23 (by decide +kernel)
def shape24 : Shape := ⟨1,2,43,2⟩
def parts24 : List Block := [⟨1500,108301714679629350342076288204800⟩,⟨1500,83197297358689523970729856204800⟩,⟨1500,61966288349054879348631424204800⟩,⟨1500,44339626238574824987780992204800⟩,⟨1500,30055334835569553400178560204800⟩,⟨1500,18858523168830041097824128204800⟩,⟨1500,10501385487618048592717696204800⟩,⟨1500,4743201261666120396859264204800⟩,⟨1500,1350335181177585022248832204800⟩,⟨946,80574560926182885958089965568⟩]
theorem ready24 : shape24.sound parts24 = true := by decide +kernel
theorem certified1_24 : Licensed shape24 3 fees1 := license ready24 (by decide +kernel)
theorem certified2_24 : Licensed shape24 3 fees2 := license ready24 (by decide +kernel)
theorem certified3_24 : Licensed shape24 3 fees3 := license ready24 (by decide +kernel)
theorem certified4_24 : Licensed shape24 3 fees4 := license ready24 (by decide +kernel)
def shape25 : Shape := ⟨1,2,32,3⟩
def parts25 : List Block := [⟨1500,108295694212372815809859079372800⟩,⟨1500,83185603637658829928517127372800⟩,⟨1500,61955448597572364428103175372800⟩,⟨1500,44332815656665680940617223372800⟩,⟨1500,30053200462807265098059271372800⟩,⟨1500,18860007747181826532429319372800⟩,⟨962,7529430879663939609735595032576⟩,⟨1500,6527574642276468768430148812800⟩,⟨1500,2311532925663627434317892812800⟩,⟨1484,314398726034268174635470159872⟩]
theorem ready25 : shape25.sound parts25 = true := by decide +kernel
theorem certified1_25 : Licensed shape25 3 fees1 := license ready25 (by decide +kernel)
theorem certified2_25 : Licensed shape25 3 fees2 := license ready25 (by decide +kernel)
theorem certified3_25 : Licensed shape25 3 fees3 := license ready25 (by decide +kernel)
theorem certified4_25 : Licensed shape25 3 fees4 := license ready25 (by decide +kernel)
def shape26 : Shape := ⟨1,2,21,4⟩
def parts26 : List Block := [⟨1500,108287685281058594239152403251200⟩,⟨1500,83162546772802956008325395251200⟩,⟨1500,61920688982494123934810387251200⟩,⟨1500,44291449238155109346607379251200⟩,⟨1500,30011085315710619571716371251200⟩,⟨1500,18822775438987057938137363251200⟩,⟨1500,10476618279712523773870355251200⟩,⟨1500,4729632957516812406915347251200⟩,⟨1500,1345759039931415165272339251200⟩,⟨946,80262349537805225300464238592⟩]
theorem ready26 : shape26.sound parts26 = true := by decide +kernel
theorem certified1_26 : Licensed shape26 3 fees1 := license ready26 (by decide +kernel)
theorem certified2_26 : Licensed shape26 3 fees2 := license ready26 (by decide +kernel)
theorem certified3_26 : Licensed shape26 3 fees3 := license ready26 (by decide +kernel)
theorem certified4_26 : Licensed shape26 3 fees4 := license ready26 (by decide +kernel)
def shape27 : Shape := ⟨1,2,10,5⟩
def parts27 : List Block := [⟨1500,108277687885686685629956259840000⟩,⟨1500,83128126764121902210154659840000⟩,⟨1500,61862009503820157868753059840000⟩,⟨1500,44215526983043110205751459840000⟩,⟨1500,29928989394279616821149859840000⟩,⟨1500,18746826244245735314948259840000⟩,⟨1500,10417586353884723287146659840000⟩,⟨1500,4693937858367038337745059840000⟩,⟨1500,1332668207090338066743459840000⟩,⟨946,79310431226594958866900582400⟩]
theorem ready27 : shape27.sound parts27 = true := by decide +kernel
theorem certified1_27 : Licensed shape27 3 fees1 := license ready27 (by decide +kernel)
theorem certified2_27 : Licensed shape27 3 fees2 := license ready27 (by decide +kernel)
theorem certified3_27 : Licensed shape27 3 fees3 := license ready27 (by decide +kernel)
theorem certified4_27 : Licensed shape27 3 fees4 := license ready27 (by decide +kernel)
def shape28 : Shape := ⟨1,2,0,6⟩
def parts28 : List Block := [⟨1500,108240756964038616808816640000000⟩,⟨1500,83023387968964138564976640000000⟩,⟨1500,61706013588408239521136640000000⟩,⟨1500,44031588614593639677296640000000⟩,⟨1500,29743067839743059033456640000000⟩,⟨1500,18583406056079217589616640000000⟩,⟨1500,10295558055824835345776640000000⟩,⟨1500,4622478631202632301936640000000⟩,⟨1500,1307122574435328458096640000000⟩,⟨946,77486828251697107744849920000⟩]
theorem ready28 : shape28.sound parts28 = true := by decide +kernel
theorem certified1_28 : Licensed shape28 3 fees1 := license ready28 (by decide +kernel)
theorem certified2_28 : Licensed shape28 3 fees2 := license ready28 (by decide +kernel)
theorem certified3_28 : Licensed shape28 3 fees3 := license ready28 (by decide +kernel)
theorem certified4_28 : Licensed shape28 3 fees4 := license ready28 (by decide +kernel)
def shape29 : Shape := ⟨2,2,0,1⟩
def parts29 : List Block := [⟨233,18642149183063022051645849600000⟩,⟨326,24955660550389313017426083840000⟩,⟨501,35873643335791022360513740800000⟩,⟨383,25476975332181538511427993600000⟩,⟨152,9659049772444284217959383040000⟩,⟨81,5044533823606200830664376320000⟩,⟨75,4607848139771351014657228800000⟩,⟨89,5390022591317420121571983360000⟩,⟨76,4536291227380707908026368000000⟩,⟨30,1773910050357316103983595520000⟩,⟨46,2701698464745267933543137280000⟩,⟨38,2215198172004841349209128960000⟩,⟨46,2661504163438069301469511680000⟩,⟨47,2696784300913039870155816960000⟩,⟨46,2617415323288974726520504320000⟩,⟨47,2651957605223369153605140480000⟩,⟨47,2629470721977884442608271360000⟩,⟨55,3048636742030280676456529920000⟩,⟨71,3890497280046390935753195520000⟩,⟨80,4323319204851806673614929920000⟩,⟨89,4735207721249487489543045120000⟩,⟨98,5124167721700623873076101120000⟩,⟨82,4215882028762616151166156800000⟩,⟨42,2134264366264533834910924800000⟩,⟨25,1262370092201712185366937600000⟩,⟨25,1256401275117805912906137600000⟩,⟨8,400790488804775396337254400000⟩,⟨25,1248547694580886305020313600000⟩,⟨34,1688510658276916171047567360000⟩,⟨8,395706971850868113148477440000⟩,⟨9,444447852054411880214691840000⟩,⟨25,1230569784342560669014425600000⟩,⟨17,833427463405351099666268160000⟩,⟨9,440127220423835246165360640000⟩,⟨8,390586221329610032794828800000⟩,⟨17,828004576846827380214988800000⟩,⟨60,2900792808048521544750858240000⟩,⟨155,7339428205763190348721029120000⟩,⟨212,9683995152616564081042391040000⟩,⟨263,11458080962826174278894223360000⟩,⟨329,13494059021463393011012075520000⟩,⟨422,15996727722343105987335290880000⟩,⟨554,18879400043619922116435640320000⟩,⟨516,15552551858709988961318338560000⟩,⟨236,6497063266410672502363914240000⟩,⟨294,7578419061324785477106401280000⟩,⟨346,8216371926779253291871764480000⟩,⟨201,4438440569697807838722785280000⟩,⟨221,4607014484831153128290385920000⟩,⟨200,3930530674374873069767884800000⟩,⟨87,1640869721535804525591920640000⟩,⟨74,1363433749988294611501056000000⟩,⟨60,1083984387173053092353802240000⟩,⟨91,1607744480699316320407388160000⟩,⟨872,13311512234870646199992975360000⟩,⟨1500,15248494917010324048674816000000⟩,⟨364,2492341977695200335467642880000⟩,⟨1500,6498336259977153003749376000000⟩,⟨1500,2248288737307961344229376000000⟩,⟨1399,277630752116037434513817600000⟩]
theorem ready29 : shape29.sound parts29 = true := by decide +kernel
theorem certified1_29 : Licensed shape29 3 fees1 := license ready29 (by decide +kernel)
theorem certified2_29 : Licensed shape29 3 fees2 := license ready29 (by decide +kernel)
theorem certified3_29 : Licensed shape29 3 fees3 := license ready29 (by decide +kernel)
theorem certified4_29 : Licensed shape29 3 fees4 := license ready29 (by decide +kernel)
def shape30 : Shape := ⟨2,2,21,0⟩
def parts30 : List Block := [⟨1500,108355579968263884876938608640000⟩,⟨1500,83326370483325508557143408640000⟩,⟨1500,62129568807708810675748208640000⟩,⟨1500,44505863060043781632753008640000⟩,⟨721,16107512055124613215037305651200⟩,⟨1500,24436093402277811712805437440000⟩,⟨1500,14598518546547209197963837440000⟩,⟨1500,7482216439933557620722237440000⟩,⟨1500,2857039178994732181080637440000⟩,⟨1500,499347708211808079039037440000⟩,⟨225,1087048844388108765167616000⟩]
theorem ready30 : shape30.sound parts30 = true := by decide +kernel
theorem certified1_30 : Licensed shape30 3 fees1 := license ready30 (by decide +kernel)
theorem certified2_30 : Licensed shape30 3 fees2 := license ready30 (by decide +kernel)
theorem certified3_30 : Licensed shape30 3 fees3 := license ready30 (by decide +kernel)
theorem certified4_30 : Licensed shape30 3 fees4 := license ready30 (by decide +kernel)
def shape31 : Shape := ⟨2,3,0,0⟩
def parts31 : List Block := [⟨1500,103666778756328555675648000000000⟩,⟨1500,70951458317078938779648000000000⟩,⟨1500,44669418076640969883648000000000⟩,⟨1500,24639340128582648987648000000000⟩,⟨1500,10679906566471976091648000000000⟩,⟨1500,2609799483876951195648000000000⟩,⟨630,68984168101287124008960000000⟩]
theorem ready31 : shape31.sound parts31 = true := by decide +kernel
theorem certified1_31 : Licensed shape31 3 fees1 := license ready31 (by decide +kernel)
theorem certified2_31 : Licensed shape31 3 fees2 := license ready31 (by decide +kernel)
theorem certified3_31 : Licensed shape31 3 fees3 := license ready31 (by decide +kernel)
theorem certified4_31 : Licensed shape31 3 fees4 := license ready31 (by decide +kernel)
end Iris71.Certificate.Corridor

namespace Iris71.Certificate.Corridor

theorem from_prices {M f : ℕ} {L : Layers (value M)} {r : Bin} {l : List Bin}
    {fees : List (ℕ × ℕ)} {s : ℕ}
    (h₀ : (1024,f) ∈ fees)
    (h : (r::l).all (fun i => decide (i.k = 0 ∨ (i.k,i.fee) ∈ fees)) = true)
    (ht : Ticketed L (Iris71.Geo.Prices f (r::l)) s) : Ticketed L (available fees) s := by
  obtain ⟨k,b,h₁,h₂⟩ := ht
  refine ⟨k,b,?_,h₂⟩
  rcases h₁ with ⟨rfl,rfl⟩|⟨a,ha,hk,rfl,rfl⟩
  · exact h₀
  exact (of_decide_eq_true (List.all_eq_true.mp h a ha)).resolve_left hk.ne'

theorem approved1 {L : Layers (value 12176043)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 6292167 (b1_0::lane1)) s) :
    Ticketed L (available fees1) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

theorem approved2 {L : Layers (value 12559854)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 6413170 (b2_0::lane2)) s) :
    Ticketed L (available fees2) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

theorem approved3 {L : Layers (value 12096628)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 6199157 (b3_0::lane3)) s) :
    Ticketed L (available fees3) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

theorem approved4 {L : Layers (value 13706000)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 6199157 (b4_0::lane4)) s) :
    Ticketed L (available fees4) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

end Iris71.Certificate.Corridor

noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical

def tuned : Fin 2 → ℕ := ![3119999,276799]
variable {N : Net Ω (Fin 5)} {G C s w M h j n D b₀ u v α β : ℕ} {t : ℚ}
variable {rows : Layers (value M)} {H F : R} {V : System}
variable {fees : List (ℕ × ℕ)} {p : Shape}
local notation "unitC" => Atlas71.Physical.factor

/-- Information needed from the raw layer inequality. The clock and the
    two tag directions are fixed across the entire pressure search. -/
structure Meter (N : Net Ω (Fin 5)) (h b₀ : ℕ) {M : ℕ}
    (rows : Layers (value M)) : Prop where
  pos : 0 < h
  step : 0 < b₀
  scale : rows.scale = (3*h*88024:ℕ)
  box : ∀ i, N.V i ≤ boxSpace slots Ω 88021 28892 tuned
  ceiling : ∀ i < rows.n, b₀*(i+1) ≤ N.T
  rank : ∀ i < rows.n, rows.R i ≤ allowed (finrank Ω (N.V (b₀*(i+1))))

theorem tuned_price (hh : Heavy H u v α β) (hn : H ≠ 0)
    (hs : V ≤ boxSpace slots Ω 88021 28892 tuned)
    (hd : ∀ f ∈ V, H^n ∣ f) (hv : V ≠ ⊥) :
    Shape.fits ⟨u,v,α,β⟩ n = true ∧ finrank Ω V ≤ Shape.room ⟨u,v,α,β⟩ n := by
  obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  obtain ⟨hx,hy,hz⟩ := (box_mem slots).mp (factorBox (hd _ hf) hf0 (hs hf))
  obtain ⟨hd₁,hd₂,hd₃⟩ := hh.lower hn n
  refine ⟨decide_eq_true ⟨hd₁.trans hx,hd₂.trans hy,(hd₃ 0).trans (hz 0),(hd₃ 1).trans (hz 1)⟩,?_⟩
  let A₀ := fun i => tuned i - n * (![α,β] i)
  let W := boxSpace slots Ω (88021-n*u) (28892-n*v) A₀
  have hw : Module.Finite Ω W := (box_good slots Ω _ _ A₀).2
  have le : V ≤ W.map (LinearMap.mulLeft Ω (H^n)) := by
    intro p hp
    obtain ⟨q,rfl⟩ := hd p hp
    have hq := (shrink slots (pow_ne_zero _ hn) hx hy hz).mp (hs hp)
    exact ⟨q,box_incl slots (Nat.sub_le_sub_left hd₁ _) (Nat.sub_le_sub_left hd₂ _)
      (fun i => Nat.sub_le_sub_left (hd₃ i) _) hq,rfl⟩
  refine (Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
  have ht := fold_rank slots Ω (88021-n*u) (28892-n*v) A₀
  rw [Fin.prod_univ_two] at ht
  exact ht

theorem Meter.forces (m : Meter N h b₀ rows)
    (hf : Force N (value (s+215100)*unitC (3*h*b₀)) D H)
    (hd : D ≤ b₀*(w*h)) (hh : Heavy H p.u p.v p.a p.b) :
    Forces rows s h w p := by
  intro i hi hr j hj
  have hd₁ : (j:ℚ)*D ≤ j*(b₀*(w*h:ℕ):ℕ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
  have hd₂ : value (s+215100)*unitC (3*h*b₀)+(j:ℚ)*D < (↑(b₀*(i+1):ℕ):ℚ) := by
    refine (add_le_add le_rfl hd₁).trans_lt ?_
    rw [m.scale] at hj
    have hh' := mul_lt_mul_of_pos_left hj (show 0 < (b₀:ℚ) by exact_mod_cast m.step)
    unfold Atlas71.Physical.factor
    push_cast at hh' ⊢
    linarith only [hh']
  have hrank := m.rank i hi
  have hn : N.V (b₀*(i+1)) ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
    exact hr.not_ge hrank
  obtain ⟨he,hb⟩ := tuned_price hh hf.1 (m.box _) (hf.2 _ (m.ceiling i hi) j hd₂) hn
  exact ⟨he,hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hb) (by norm_num)) (Nat.cast_nonneg _))⟩

theorem Meter.exclude (m : Meter N h b₀ rows) (ht : Ticketed rows (available fees) s)
    (hd : D ≤ b₀*(w*h)) (hf : Force N (value (s+215100)*unitC (3*h*b₀)) D H)
    (hp : Licensed p w fees) : ¬ Heavy H p.u p.v p.a p.b :=
  fun hh => hp.excludes m.pos m.scale ht (m.forces hf hd hh)

theorem Meter.enhanced_forces (m : Meter N h b₀ rows)
    (pr : Presented N (3*h*b₀)) (hs : value (s+215100)*88024 < 6499)
    (hf : Force N (value (s+215100)*unitC (3*h*b₀)) (3*h*b₀) H)
    (hy : wt (idxF slots) H = 1) (hh : Heavy H p.u p.v p.a p.b) :
    EnhancedForces rows s h 3 p := by
  intro i hi hr j hj
  rw [m.scale] at hj
  have hstep : 0 < (b₀:ℚ) := by exact_mod_cast m.step
  have hd : value (s+215100)*unitC (3*h*b₀)+(j:ℚ)*(3*h*b₀:ℕ) < (↑(b₀*(i+1):ℕ):ℚ) := by
    have hh' := mul_lt_mul_of_pos_left hj hstep
    unfold Atlas71.Physical.factor
    push_cast at hh' ⊢
    linarith only [hh']
  have hl : Shape.bump (j+1) ≤ j := by
    unfold Shape.bump
    split <;> omega
  have hg : 0 < Shape.bump (j+1) → value (s+215100)*unitC (3*h*b₀) < (j:ℚ)*(3*h*b₀:ℕ) := by
    intro hj'
    have he : 6499 ≤ (j:ℚ) := by
      exact_mod_cast (show 6499 ≤ j by unfold Shape.bump at hj'; split at hj' <;> omega)
    have hC : 0 < ((3*h*b₀:ℕ):ℚ) := by
      have := m.pos
      have := m.step
      positivity
    have hu := mul_lt_mul_of_pos_right (hs.trans_le he) hC
    unfold Atlas71.Physical.factor
    push_cast at hu ⊢
    linarith only [hu]
  obtain ⟨W,hw,hdW,hx,hy',hz⟩ := pr.boost hf hy hl hg (m.ceiling i hi) hd
  let q : Shape := ⟨(j+1)*p.u+Shape.bump (j+1),(j+1)*p.v+Shape.bump (j+1),
    (j+1)*p.a,(j+1)*p.b⟩
  have hh' : Heavy W q.u q.v q.a q.b := by
    refine ⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.1) _).trans hx,
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.2.1) _).trans hy',?_,?_⟩
    · exact (Nat.mul_le_mul_left _ hh.2.2.1).trans (hz 0)
    exact (Nat.mul_le_mul_left _ hh.2.2.2).trans (hz 1)
  have hrank := m.rank i hi
  have hn : N.V (b₀*(i+1)) ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
    exact hr.not_ge hrank
  obtain ⟨he,hb⟩ := tuned_price (n:=1) hh' hw (m.box _)
    (fun f h => by rw [pow_one];exact hdW f h) hn
  constructor
  · simpa only [Shape.fits,Shape.fastFits,q,one_mul] using he
  have hb' : finrank Ω (N.V (b₀*(i+1))) ≤ p.fastRoom (j+1) := by
    simpa only [Shape.room,Shape.fastRoom,q,one_mul,Nat.sub_sub] using hb
  exact hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hb') (by norm_num)) (Nat.cast_nonneg _))

theorem Meter.enhanced_exclude (m : Meter N h b₀ rows) (pr : Presented N (3*h*b₀))
    (hs : value (s+215100)*88024 < 6499) (ht : Ticketed rows (available fees) s)
    (hf : Force N (value (s+215100)*unitC (3*h*b₀)) (3*h*b₀) H)
    (hp : EnhancedLicensed p 3 fees)
    (cut : ¬ Heavy H shape16.u shape16.v shape16.a shape16.b)
    (hu : shape16.u ≤ p.u) (hv : 1 ≤ p.v) : ¬ Heavy H p.u p.v p.a p.b := by
  intro hh
  have hy : wt (idxF slots) H = 1 := by
    simp only [shape16] at cut hu
    unfold Heavy at hh cut
    omega
  exact hp.excludes m.pos m.scale ht (m.enhanced_forces (p:=p) pr hs hf hy hh)

end Iris71.Certificate.Corridor
end

noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical

variable {N : Net Ω (Fin 5)} {G C s w M h j n D b₀ : ℕ} {t : ℚ}
variable {rows : Layers (value M)} {H F : R}
variable {fees : List (ℕ × ℕ)} {p : Shape}
local notation "unitC" => Atlas71.Physical.factor

structure Rates (w : ℕ) (fees : List (ℕ × ℕ)) : Prop where
  cut0 : Licensed shape0 w fees
  cut1 : Licensed shape1 w fees
  cut2 : Licensed shape2 w fees
  cut3 : Licensed shape3 w fees
  cut4 : Licensed shape4 w fees
  cut5 : Licensed shape5 w fees
  cut6 : Licensed shape6 w fees
  cut7 : Licensed shape7 w fees
  cut8 : Licensed shape8 w fees
  cut9 : Licensed shape9 w fees
  cut10 : Licensed shape10 w fees
  cut11 : Licensed shape11 w fees
  cut12 : Licensed shape12 w fees
  cut13 : Licensed shape13 w fees
  cut14 : Licensed shape14 3 fees
  cut15 : Licensed shape15 3 fees
  cut16 : Licensed shape16 3 fees
  cut17 : Licensed shape17 3 fees
  cut18 : Licensed shape18 3 fees
  cut19 : Licensed shape19 3 fees
  cut20 : Licensed shape20 3 fees
  cut21 : Licensed shape21 3 fees
  cut22 : Licensed shape22 3 fees
  cut23 : Licensed shape23 3 fees
  cut24 : Licensed shape24 3 fees
  cut25 : Licensed shape25 3 fees
  cut26 : Licensed shape26 3 fees
  cut27 : Licensed shape27 3 fees
  cut28 : Licensed shape28 3 fees
  cut29 : Licensed shape29 3 fees
  cut30 : Licensed shape30 3 fees
  cut31 : Licensed shape31 3 fees

/-- After the window is fixed, all early divisors satisfy the same
    estimates even when the gate differs from the motion cutoff. -/
structure Bounded (N : Net Ω (Fin 5)) (t : ℚ) (G C : ℕ) : Prop where
  weights : Weigh N G C
  rich : ∃ i ≤ N.T, t < (i:ℚ) ∧ ∃ f ∈ N.V i, f ≠ 0 ∧ SmallFactor f
  stationary : ∀ {F}, Force N t G F → staticFee slots F < 110/10
  moving : ∀ {F}, Force N t C F → Slim F

theorem stallCuts {x y a b : ℕ}
    (c0 : ¬ (154 ≤ x ∧ 0 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c1 : ¬ (122 ≤ x ∧ 12 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c2 : ¬ (108 ≤ x ∧ 19 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c3 : ¬ (99 ≤ x ∧ 22 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c4 : ¬ (94 ≤ x ∧ 24 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c5 : ¬ (90 ≤ x ∧ 25 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c6 : ¬ (85 ≤ x ∧ 26 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c7 : ¬ (81 ≤ x ∧ 27 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c8 : ¬ (76 ≤ x ∧ 28 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c9 : ¬ (71 ≤ x ∧ 29 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c10 : ¬ (62 ≤ x ∧ 30 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c11 : ¬ (53 ≤ x ∧ 32 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c12 : ¬ (35 ≤ x ∧ 34 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c13 : ¬ (0 ≤ x ∧ 38 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    : 10 * ((14448:ℤ)^2 * (2*x-y) + 2*14448*73576*y) < 110*88024^2 := by
  have v0 : x ≤ 153 := Nat.le_of_not_gt (fun v => c0 ⟨v,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 12 y with h1|h1
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v1 : x ≤ 121 := Nat.le_of_not_gt (fun v => c1 ⟨v,h1,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 19 y with h2|h2
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v2 : x ≤ 107 := Nat.le_of_not_gt (fun v => c2 ⟨v,h2,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 22 y with h3|h3
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v3 : x ≤ 98 := Nat.le_of_not_gt (fun v => c3 ⟨v,h3,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 24 y with h4|h4
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v4 : x ≤ 93 := Nat.le_of_not_gt (fun v => c4 ⟨v,h4,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 25 y with h5|h5
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v5 : x ≤ 89 := Nat.le_of_not_gt (fun v => c5 ⟨v,h5,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 26 y with h6|h6
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v6 : x ≤ 84 := Nat.le_of_not_gt (fun v => c6 ⟨v,h6,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 27 y with h7|h7
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v7 : x ≤ 80 := Nat.le_of_not_gt (fun v => c7 ⟨v,h7,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 28 y with h8|h8
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v8 : x ≤ 75 := Nat.le_of_not_gt (fun v => c8 ⟨v,h8,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 29 y with h9|h9
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v9 : x ≤ 70 := Nat.le_of_not_gt (fun v => c9 ⟨v,h9,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 30 y with h10|h10
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v10 : x ≤ 61 := Nat.le_of_not_gt (fun v => c10 ⟨v,h10,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 32 y with h11|h11
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v11 : x ≤ 52 := Nat.le_of_not_gt (fun v => c11 ⟨v,h11,Nat.zero_le _,Nat.zero_le _⟩)
  rcases le_or_gt 34 y with h12|h12
  swap
  · clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
    omega
  have v12 : x ≤ 34 := Nat.le_of_not_gt (fun v => c12 ⟨v,h12,Nat.zero_le _,Nat.zero_le _⟩)
  have h13 : y ≤ 37 := Nat.le_of_not_gt (fun v => c13 ⟨Nat.zero_le _,v,Nat.zero_le _,Nat.zero_le _⟩)
  clear c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  omega

theorem billCuts {x y a b : ℕ} (hi : y ≤ 2*x)
    (c14 : ¬ (6 ≤ x ∧ 1 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c15 : ¬ (4 ≤ x ∧ 1 ≤ y ∧ 0 ≤ a ∧ 8 ≤ b))
    (c16 : ¬ (3 ≤ x ∧ 2 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c17 : ¬ (9 ≤ x ∧ 0 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    (c18 : ¬ (0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ a ∧ 31 ≤ b))
    (c19 : ¬ (0 ≤ x ∧ 0 ≤ y ∧ 35001 ≤ a ∧ 0 ≤ b))
    (c20 : ¬ (5 ≤ x ∧ 1 ≤ y ∧ 0 ≤ a ∧ 1 ≤ b))
    (c21 : ¬ (4 ≤ x ∧ 1 ≤ y ∧ 326 ≤ a ∧ 0 ≤ b))
    (c22 : ¬ (1 ≤ x ∧ 2 ≤ y ∧ 65 ≤ a ∧ 0 ≤ b))
    (c23 : ¬ (1 ≤ x ∧ 2 ≤ y ∧ 54 ≤ a ∧ 1 ≤ b))
    (c24 : ¬ (1 ≤ x ∧ 2 ≤ y ∧ 43 ≤ a ∧ 2 ≤ b))
    (c25 : ¬ (1 ≤ x ∧ 2 ≤ y ∧ 32 ≤ a ∧ 3 ≤ b))
    (c26 : ¬ (1 ≤ x ∧ 2 ≤ y ∧ 21 ≤ a ∧ 4 ≤ b))
    (c27 : ¬ (1 ≤ x ∧ 2 ≤ y ∧ 10 ≤ a ∧ 5 ≤ b))
    (c28 : ¬ (1 ≤ x ∧ 2 ≤ y ∧ 0 ≤ a ∧ 6 ≤ b))
    (c29 : ¬ (2 ≤ x ∧ 2 ≤ y ∧ 0 ≤ a ∧ 1 ≤ b))
    (c30 : ¬ (2 ≤ x ∧ 2 ≤ y ∧ 21 ≤ a ∧ 0 ≤ b))
    (c31 : ¬ (2 ≤ x ∧ 3 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b))
    : x ≤ 8 ∧ y ≤ 2 ∧ (1 < y → (x ≤ 1 ∧ a + 11*b ≤ 64) ∨ (x ≤ 2 ∧ a ≤ 20 ∧ b = 0)) ∧ a ≤ 35000 ∧ b ≤ 30 ∧
      (0 < y → x ≤ 3 ∨ (x ≤ 5 ∧ b ≤ 7 ∧ a ≤ 325 ∧ (4 < x → b = 0))) := by
  have ca : a ≤ 35000 := Nat.le_of_not_gt (fun h => c19 ⟨Nat.zero_le _,Nat.zero_le _,h,Nat.zero_le _⟩)
  have cb : b ≤ 30 := Nat.le_of_not_gt (fun h => c18 ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,h⟩)
  have cx : x ≤ 8 := Nat.le_of_not_gt (fun h => c17 ⟨h,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩)
  have cy (h : 2 ≤ y) : x ≤ 2 := Nat.le_of_not_gt (fun hx => c16 ⟨hx,h,Nat.zero_le _,Nat.zero_le _⟩)
  have hy : y ≤ 2 := by
    by_contra! h
    exact c31 ⟨by omega,h,Nat.zero_le _,Nat.zero_le _⟩
  refine ⟨cx,hy,?_,ca,cb,?_⟩
  · intro h
    have xpos : 1 ≤ x := by omega
    have x2 := cy h
    rcases le_or_gt x 1 with m|m
    · left
      refine ⟨m,?_⟩
      have top : b ≤ 5 := Nat.le_of_not_gt (fun v => c28 ⟨xpos,h,Nat.zero_le _,v⟩)
      have p22 (hb : 0 ≤ b) : a ≤ 64 := Nat.le_of_not_gt (fun v => c22 ⟨xpos,h,v,hb⟩)
      have p23 (hb : 1 ≤ b) : a ≤ 53 := Nat.le_of_not_gt (fun v => c23 ⟨xpos,h,v,hb⟩)
      have p24 (hb : 2 ≤ b) : a ≤ 42 := Nat.le_of_not_gt (fun v => c24 ⟨xpos,h,v,hb⟩)
      have p25 (hb : 3 ≤ b) : a ≤ 31 := Nat.le_of_not_gt (fun v => c25 ⟨xpos,h,v,hb⟩)
      have p26 (hb : 4 ≤ b) : a ≤ 20 := Nat.le_of_not_gt (fun v => c26 ⟨xpos,h,v,hb⟩)
      have p27 (hb : 5 ≤ b) : a ≤ 9 := Nat.le_of_not_gt (fun v => c27 ⟨xpos,h,v,hb⟩)
      interval_cases b <;> first | omega
    · right
      exact ⟨x2,Nat.le_of_not_gt (fun v => c30 ⟨m,h,v,Nat.zero_le _⟩),
        Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun v => c29 ⟨m,h,Nat.zero_le _,v⟩))⟩
  intro h
  rcases le_or_gt x 3 with small|large
  · exact Or.inl small
  refine Or.inr ⟨Nat.le_of_not_gt (fun v => c14 ⟨v,h,Nat.zero_le _,Nat.zero_le _⟩),
    Nat.le_of_not_gt (fun v => c15 ⟨large,h,Nat.zero_le _,v⟩),
    Nat.le_of_not_gt (fun v => c21 ⟨large,h,v,Nat.zero_le _⟩),?_⟩
  intro hx
  exact Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun v => c20 ⟨hx,h,Nat.zero_le _,v⟩))

theorem Meter.bounded (m : Meter N h b₀ rows) (ht : Ticketed rows (available fees) s)
    (hd : G ≤ b₀*(w*h)) (rate : Rates w fees) (hq : Weigh N G (3*h*b₀)) :
    Bounded N (value (s+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  refine ⟨hq,?_,?_,?_⟩
  · by_contra he
    apply rate.cut0.excludes m.pos m.scale ht
    intro i hi hr j hj
    rw [m.scale] at hj
    have ht' : value (s+215100)*unitC (3*h*b₀) < (↑(b₀*(i+1):ℕ):ℚ) := by
      have hj' := (le_add_of_nonneg_right (show 0 ≤ (j:ℚ)*(w*h:ℕ) by positivity)).trans_lt hj
      have hh' := mul_lt_mul_of_pos_left hj' (show 0 < (b₀:ℚ) by exact_mod_cast m.step)
      unfold Atlas71.Physical.factor
      push_cast at hh' ⊢
      linarith only [hh']
    have hn : N.V (b₀*(i+1)) ≠ ⊥ := by
      intro h₁
      have he' := m.rank i hi
      rw [h₁,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at he'
      exact hr.not_ge he'
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exfalso
    apply he
    refine ⟨_,m.ceiling i hi,ht',f,hf,hne,?_⟩
    obtain ⟨a,b,c⟩ := (box_mem slots).mp (m.box _ hf)
    apply (box_mem slots).mpr
    refine ⟨a,b,fun k => (c k).trans ?_⟩
    fin_cases k <;> decide
  · intro F hf
    have cut0 := m.exclude ht hd hf rate.cut0
    have cut1 := m.exclude ht hd hf rate.cut1
    have cut2 := m.exclude ht hd hf rate.cut2
    have cut3 := m.exclude ht hd hf rate.cut3
    have cut4 := m.exclude ht hd hf rate.cut4
    have cut5 := m.exclude ht hd hf rate.cut5
    have cut6 := m.exclude ht hd hf rate.cut6
    have cut7 := m.exclude ht hd hf rate.cut7
    have cut8 := m.exclude ht hd hf rate.cut8
    have cut9 := m.exclude ht hd hf rate.cut9
    have cut10 := m.exclude ht hd hf rate.cut10
    have cut11 := m.exclude ht hd hf rate.cut11
    have cut12 := m.exclude ht hd hf rate.cut12
    have cut13 := m.exclude ht hd hf rate.cut13
    simp only [shape0,shape1,shape2,shape3,shape4,shape5,shape6,shape7,shape8,shape9,shape10,shape11,shape12,shape13] at cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
    rw [staticFee,jetArea,div_lt_iff₀ (by norm_num)]
    suffices 10 * jetCoef (wt (jetF slots) F) (wt (idxF slots) F) < 110*88024^2 by
      rw [div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast this
    exact stallCuts cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
  intro F hf
  have he : 3*h*b₀ ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀]
  have cut14 := m.exclude ht he hf rate.cut14
  have cut15 := m.exclude ht he hf rate.cut15
  have cut16 := m.exclude ht he hf rate.cut16
  have cut17 := m.exclude ht he hf rate.cut17
  have cut18 := m.exclude ht he hf rate.cut18
  have cut19 := m.exclude ht he hf rate.cut19
  have cut20 := m.exclude ht he hf rate.cut20
  have cut21 := m.exclude ht he hf rate.cut21
  have cut22 := m.exclude ht he hf rate.cut22
  have cut23 := m.exclude ht he hf rate.cut23
  have cut24 := m.exclude ht he hf rate.cut24
  have cut25 := m.exclude ht he hf rate.cut25
  have cut26 := m.exclude ht he hf rate.cut26
  have cut27 := m.exclude ht he hf rate.cut27
  have cut28 := m.exclude ht he hf rate.cut28
  have cut29 := m.exclude ht he hf rate.cut29
  have cut30 := m.exclude ht he hf rate.cut30
  have cut31 := m.exclude ht he hf rate.cut31
  simp only [shape14,shape15,shape16,shape17,shape18,shape19,shape20,shape21,shape22,shape23,shape24,shape25,shape26,shape27,shape28,shape29,shape30,shape31] at cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31

  have hindex : wt (idxF slots) F ≤ 2 * wt (jetF slots) F := by
    apply Finset.sup_le
    intro e he
    have hle : jetF slots e ≤ wt (jetF slots) F := Finset.le_sup (f := jetF slots) he
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hle)
    unfold idxF jetF
    omega
  have r := billCuts hindex cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2⟩

variable {P : Ideal R} {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
theorem early_small (he : Early N t P) (th : Bounded N t G C)
    (h : P = Ideal.span {F}) : SmallFactor F := by
  obtain ⟨i,hi,hb,f,hf,hn,hs⟩ := th.rich
  have hm := N.vanish (I:=P) hi (Nat.cast_lt.mp (he.2.2.trans_lt hb)) hf
  rw [h,Ideal.mem_span_singleton] at hm
  exact factorBox hm hn hs
theorem stationary_sum (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Bounded N t G C) :
    staticFee slots (∏ P ∈ A₀, φ P) < 110/10 := by
  apply th.stationary
  apply hs.force
  intro P hP
  have hp := hs.prime P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi⟩ := factor_deriv (early_small hl th hx) hp
  exact force_one th.weights.valid hl.1 hp hx hl.2.2 ⟨i,hi,th.weights.high i⟩
theorem travelling_sum (hs : Iris71.Geo.DivisorBox.Roots A₀ φ) (he : ∀ P ∈ A₀, Early N t P) (th : Bounded N t G C)
    (hm : ∀ P ∈ A₀, ¬ Fixed (φ P)) : Slim (∏ P ∈ A₀, φ P) := by
  apply th.moving
  apply hs.force
  intro P hP
  have hx := hs.span P hP
  have hl := he P hP
  obtain ⟨i,hi,hw⟩ := moving_deriv th.weights (early_small hl th hx) (hm _ hP)
  exact force_one th.weights.valid hl.1 (hs.prime P hP) hx hl.2.2 ⟨i,hi,hw.le⟩
theorem charges1 : Rates 52 fees1 := ⟨
  certified1_0,certified1_1,certified1_2,certified1_3,certified1_4,
  certified1_5,certified1_6,certified1_7,certified1_8,certified1_9,
  certified1_10,certified1_11,certified1_12,certified1_13,certified1_14,
  certified1_15,certified1_16,certified1_17,certified1_18,certified1_19,
  certified1_20,certified1_21,
  certified1_22,certified1_23,certified1_24,certified1_25,certified1_26,certified1_27,certified1_28,certified1_29,certified1_30,certified1_31⟩
theorem bounds1 {L : Layers (value 12176043)}
    (m : Meter N h b₀ L) (hd : G ≤ b₀*(52*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 6292167 (b1_0::lane1)) (b1_0::lane1) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate first1 route1 hL hR
  exact ⟨i,j,a,m.bounded (approved1 a.good) hd charges1 q⟩

theorem charges2 : Rates 53 fees2 := ⟨
  certified2_0,certified2_1,certified2_2,certified2_3,certified2_4,
  certified2_5,certified2_6,certified2_7,certified2_8,certified2_9,
  certified2_10,certified2_11,certified2_12,certified2_13,certified2_14,
  certified2_15,certified2_16,certified2_17,certified2_18,certified2_19,
  certified2_20,certified2_21,
  certified2_22,certified2_23,certified2_24,certified2_25,certified2_26,certified2_27,certified2_28,certified2_29,certified2_30,certified2_31⟩
theorem bounds2 {L : Layers (value 12559854)}
    (m : Meter N h b₀ L) (hd : G ≤ b₀*(53*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 6413170 (b2_0::lane2)) (b2_0::lane2) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate first2 route2 hL hR
  exact ⟨i,j,a,m.bounded (approved2 a.good) hd charges2 q⟩

theorem charges3 : Rates 49 fees3 := ⟨
  certified3_0,certified3_1,certified3_2,certified3_3,certified3_4,
  certified3_5,certified3_6,certified3_7,certified3_8,certified3_9,
  certified3_10,certified3_11,certified3_12,certified3_13,certified3_14,
  certified3_15,certified3_16,certified3_17,certified3_18,certified3_19,
  certified3_20,certified3_21,
  certified3_22,certified3_23,certified3_24,certified3_25,certified3_26,certified3_27,certified3_28,certified3_29,certified3_30,certified3_31⟩
theorem bounds3 {L : Layers (value 12096628)}
    (m : Meter N h b₀ L) (hd : G ≤ b₀*(49*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 6199157 (b3_0::lane3)) (b3_0::lane3) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate first3 route3 hL hR
  exact ⟨i,j,a,m.bounded (approved3 a.good) hd charges3 q⟩

theorem charges4 : Rates 34 fees4 := ⟨
  certified4_0,certified4_1,certified4_2,certified4_3,certified4_4,
  certified4_5,certified4_6,certified4_7,certified4_8,certified4_9,
  certified4_10,certified4_11,certified4_12,certified4_13,certified4_14,
  certified4_15,certified4_16,certified4_17,certified4_18,certified4_19,
  certified4_20,certified4_21,
  certified4_22,certified4_23,certified4_24,certified4_25,certified4_26,certified4_27,certified4_28,certified4_29,certified4_30,certified4_31⟩
theorem bounds4 {L : Layers (value 13706000)}
    (m : Meter N h b₀ L) (hd : G ≤ b₀*(34*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 6199157 (b4_0::lane4)) (b4_0::lane4) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate first4 route4 hL hR
  exact ⟨i,j,a,m.bounded (approved4 a.good) hd charges4 q⟩

end Iris71.Certificate.Corridor
end

namespace Iris71.Certificate
open Finset
namespace JointPlan
def clockRow (n S T₀ d mode s δ b v denom z a T u c D : ℕ) (P : ℕ → ℕ)
    (l r t q : ℕ) : Bool :=
  if t = 3 then
    let h := decode s mode a T z l q
    timedTest mode n S T₀ s δ b v denom z (a + h.extra) T (width q) h.p h.p₂ h.p₃ h.u h.v h.f l
  else moveTest d S a T u c D P l r t q

def clockCost (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
  if t = 3 then min (diff «X» l r) ((r-l)*width q)
  else moveCost S z a T D R P «X» l r t q

def clockCheck (n S M T₀ d mode s δ b v denom z a T u c D plan : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
  runCheck n M plan (clockRow n S T₀ d mode s δ b v denom z a T u c D P) (clockCost S z a T D R P «X»)

variable {ι : Type} {I : Finset ι} {weight t N : ι → ℚ}
variable {n S M T₀ mode s δ b v denom z a T u c D plan : ℕ} {R P «X» : ℕ → ℕ}
variable {F : Motion} {Q W : ℚ} {L : Layers (rat S M)}

theorem clockCheck.sound
    (H : F.Together mode L I weight t N (rat S T₀) (rat S s) (rat S δ) (rat S b) Q)
    (hX : PayTable L n S «X») (hR : Roots n S F.dim R P)
    (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < denom)
    (hQ : rat denom v ≤ Q) (hRate : MotionRate F W (rat S a) (rat S T))
    (h : clockCheck n S M T₀ F.dim mode s δ b v denom z a T u c D plan R P «X» = true) :
    AtMass I weight t W (rat S z) := by
  intro J hJ hp hw
  by_contra! hz
  have h₁ := fun i hi => H.nonneg i (hJ hi)
  have h₂ := fun i hi => H.price i (hJ hi)
  have hv : Moving L F.dim (mean J weight t) (rat S a) (rat S T) :=
    fun i hi hiR => (H.source.layer J hJ hp i hi hiR).moving hRate h₁ hw h₂
  have hm := moving_increase hv hz.le
  apply (L.integrate_density (rat_nonneg _ _) hR.count).not_gt
  apply runCheck.sound hR.scale _ h
  intro l r k q hlr hbound ht
  unfold clockRow at ht
  unfold clockCost
  by_cases hk : k = 3
  · rw [ite_eq_left hk] at ht ⊢
    rw [rat_min_cap hR.scale]
    refine le_min (hX.segment hlr.le hbound) ?_
    calc
      _ ≤ segment l r (fun _ => rat S (width q)) := by
        apply segment_le hlr.le
        intro j hlj _
        apply L.density_le
        refine ⟨rat_nonneg _ _,?_⟩
        intro i hi hji
        have hli : strip n l < L.R i :=
          lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlj) (Nat.cast_nonneg n)) hji
        have hiR := (strip_nonneg n l).trans_lt hli
        obtain ⟨U,V,hP,hal,hfixed⟩ := H.layer J hJ hp i hi hiR
        have hc := hfixed.moving hRate h₁ hw h₂
        exact timedTest.sound hR.count hS hs hδ hδs hb hr ht hP hQ hli hal
          ((rat_le hR.scale).mpr (Nat.le_add_right ..)) hz.le hc
      _ = _ := by rw [segment_const,rat,rat,Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
  rw [ite_eq_right hk] at ht ⊢
  -- [ag1 esp_quinticrows_nat: twoPaneMove]
  unfold moveTest at ht
  unfold moveCost
  rcases k with _ | _ | k
  · exact hX.segment hlr.le hbound
  · exact (end_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
      (endOK.sound F.good hR.scale ht)).trans (endCost.sound hR.scale hlr.le)
  · exact (affine_segment hR hm F.good hRate.scale (rat_nonneg _ _) hlr hbound
      (affineOK.sound F.good hR.scale ht)).trans (affineCost.sound hR.scale hlr.le)

end JointPlan

def MoveRows.clockCheck (J : MoveRows) (n S M T₀ TE d mode s δ b v denom : ℕ) (C : Rates)
    (R P «X» : ℕ → ℕ) : Bool :=
  J.toRows.check T₀ TE fun i =>
    C.check S (J.w i) (J.a i) (J.T i) &&
    JointPlan.clockCheck n S M T₀ d mode s δ b v denom (J.z (i+1)) (J.a i) (J.T i)
      (J.u i) (J.c i) (J.D i) (J.plan i) R P «X»

theorem MoveRows.clockReady {ι : Type} {I : Finset ι} {weight t N : ι → ℚ}
    {J : MoveRows} {n S M T₀ TE mode s δ b v denom : ℕ} {L : Layers (rat S M)}
    {F : Motion} {Q : ℚ} {C : Rates} {R P «X» : ℕ → ℕ}
    (H : F.Together mode L I weight t N (rat S T₀) (rat S s) (rat S δ) (rat S b) Q)
    (hX : PayTable L n S «X») (hR : Roots n S F.dim R P) (hC : C.Valid F)
    (hS : S = 100000000) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 < b) (hr : 0 < denom) (hQ : rat denom v ≤ Q)
    (h : J.clockCheck n S M T₀ TE F.dim mode s δ b v denom C R P «X» = true) :
    J.toRows.Ready S T₀ TE I weight t := by
  apply Rows.ready hR.scale h
  intro j _ hj
  rw [Bool.and_eq_true] at hj
  exact JointPlan.clockCheck.sound H hX hR hS hs hδ hδs hb hr hQ (Rates.check.sound hR.scale hC hj.1) hj.2

end Iris71.Certificate
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical.Revised Koala73.Geometry Finset Module
open Koala6971.Order2 (Source2)
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L)
open Iris71.Geo
open scoped Classical
variable {g F : Decoders} {t : Finset K} {w : K} {r : I → K} {B V : Polynomial K} {a h : ℕ}
local notation "unitC" => Atlas71.Physical.factor

/-- A complete choice of layers, disjoint pressure window and divisor gate. -/
structure Selection (N : Net Ω (Fin 5)) (G C : ℕ) (E : ℚ) {M : ℕ}
    (L : Layers (value M)) (f : ℕ) (l : List Bin) (i j : Bin) : Prop where
  survey : WindowSurvey N G C E L
  located : Located N C L (Prices f l) l i j
  bounded : Bounded N (value (j.gap+215100)*unitC C) G C

end Iris71.Certificate.Corridor
end
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
namespace Iris71.Certificate.Corridor
def feesPeak : List (ℕ × ℕ) := [(1,17305),(79,1006369),(166,1880139),(219,2334999),(225,2383362),(229,2415270),(234,2454784),(240,2501662),(254,2608804),(270,2727516),(285,2835304),(312,3021098),(336,3177734),(356,3302392),(402,3569806),(455,3846455),(498,4047686),(533,4196922),(562,4311070),(586,4399225),(604,4461677),(611,4485130),(613,4491746),(614,4495040),(615,4498324),(617,4504865),(620,4514605),(621,4517833),(622,4521052),(626,4533833),(629,4543322),(630,4546466),(633,4555843),(636,4565137),(641,4580442),(651,4610366),(663,4645075),(674,4675753),(684,4702705),(693,4726207),(700,4743995),(706,4758901),(712,4773496),(718,4787780),(724,4801754),(730,4815421),(735,4826576),(741,4839683),(745,4848252),(755,4869087),(767,4892990),(777,4911999),(788,4931963),(809,4967350),(863,5042260),(937,5108571),(987,5130500),(1024,5135242)]
theorem certifiedPeak_0 : Licensed shape0 47 feesPeak := license ready0 (by decide +kernel)
theorem certifiedPeak_1 : Licensed shape1 47 feesPeak := license ready1 (by decide +kernel)
theorem certifiedPeak_2 : Licensed shape2 47 feesPeak := license ready2 (by decide +kernel)
theorem certifiedPeak_3 : Licensed shape3 47 feesPeak := license ready3 (by decide +kernel)
theorem certifiedPeak_4 : Licensed shape4 47 feesPeak := license ready4 (by decide +kernel)
theorem certifiedPeak_5 : Licensed shape5 47 feesPeak := license ready5 (by decide +kernel)
theorem certifiedPeak_6 : Licensed shape6 47 feesPeak := license ready6 (by decide +kernel)
theorem certifiedPeak_7 : Licensed shape7 47 feesPeak := license ready7 (by decide +kernel)
theorem certifiedPeak_8 : Licensed shape8 47 feesPeak := license ready8 (by decide +kernel)
theorem certifiedPeak_9 : Licensed shape9 47 feesPeak := license ready9 (by decide +kernel)
theorem certifiedPeak_10 : Licensed shape10 47 feesPeak := license ready10 (by decide +kernel)
theorem certifiedPeak_11 : Licensed shape11 47 feesPeak := license ready11 (by decide +kernel)
theorem certifiedPeak_12 : Licensed shape12 47 feesPeak := license ready12 (by decide +kernel)
theorem certifiedPeak_13 : Licensed shape13 47 feesPeak := license ready13 (by decide +kernel)
def partsPeak14 : List Block := [⟨1200,89623853054952846026342400000000⟩,⟨1200,74472822488134557263462400000000⟩,⟨1200,60980013425646209492582400000000⟩,⟨1200,49054654094241133913702400000000⟩,⟨1200,38605972720672661726822400000000⟩,⟨1200,20302046438096029898244096000000⟩,⟨1200,7614669454176601925222400000000⟩,⟨1200,3763416685362821097062400000000⟩,⟨1200,1469844220925814924902400000000⟩,⟨1200,348771403395823103115264000000⟩,⟨574,12401243051179925569536000000⟩]
theorem readyPeak14 : shape14.fastSound partsPeak14 = true := by decide +kernel
theorem certifiedPeak_14 : EnhancedLicensed shape14 3 feesPeak := fastLicense readyPeak14 (by decide +kernel)
def partsPeak15 : List Block := [⟨1200,89589079037046068160469401600000⟩,⟨1200,74601683890250208349755801600000⟩,⟨1200,61555324631353026278562201600000⟩,⟨1200,50276695264208145242888601600000⟩,⟨1200,40600503275541201338735001600000⟩,⟨1200,22352073050798936624568729600000⟩,⟨1200,9307770158060066474400153600000⟩,⟨1200,5310493192988481666259353600000⟩,⟨1200,2698747453852363845638553600000⟩,⟨1200,1140635467786179060537753600000⟩,⟨1200,340892826482166158956953600000⟩,⟨1200,40888186190336788896153600000⟩,⟨47,1761327119633177640960000⟩]
theorem readyPeak15 : shape15.fastSound partsPeak15 = true := by decide +kernel
theorem certifiedPeak_15 : EnhancedLicensed shape15 3 feesPeak := fastLicense readyPeak15 (by decide +kernel)
theorem certifiedPeak_16 : Licensed shape16 3 feesPeak := license ready16 (by decide +kernel)
theorem certifiedPeak_17 : Licensed shape17 3 feesPeak := license ready17 (by decide +kernel)
theorem certifiedPeak_18 : Licensed shape18 3 feesPeak := license ready18 (by decide +kernel)
theorem certifiedPeak_19 : Licensed shape19 3 feesPeak := license ready19 (by decide +kernel)
def partsPeak20 : List Block := [⟨1200,90187577690774368233317990400000⟩,⟨1200,76073436698663474567833190400000⟩,⟨1200,63481759529959483706828390400000⟩,⟨1200,52320962494751746818303590400000⟩,⟨1200,42500749784305474270258790400000⟩,⟨1200,23335384104228904427925504000000⟩,⟨1200,9530817483826652872015872000000⟩,⟨1200,5286264496381007107817472000000⟩,⟨1200,2546300556900170641539072000000⟩,⟨1200,974634371240303217180672000000⟩,⟨1200,240698561594716578742272000000⟩,⟨1200,19649666493874470223872000000⟩,⟨47,272209866075808727040000⟩]
theorem readyPeak20 : shape20.fastSound partsPeak20 = true := by decide +kernel
theorem certifiedPeak_20 : EnhancedLicensed shape20 3 feesPeak := fastLicense readyPeak20 (by decide +kernel)
theorem certifiedPeak_21 : Licensed shape21 3 feesPeak := license ready21 (by decide +kernel)
theorem certifiedPeak_22 : Licensed shape22 3 feesPeak := license ready22 (by decide +kernel)
theorem certifiedPeak_23 : Licensed shape23 3 feesPeak := license ready23 (by decide +kernel)
theorem certifiedPeak_24 : Licensed shape24 3 feesPeak := license ready24 (by decide +kernel)
theorem certifiedPeak_25 : Licensed shape25 3 feesPeak := license ready25 (by decide +kernel)
theorem certifiedPeak_26 : Licensed shape26 3 feesPeak := license ready26 (by decide +kernel)
theorem certifiedPeak_27 : Licensed shape27 3 feesPeak := license ready27 (by decide +kernel)
theorem certifiedPeak_28 : Licensed shape28 3 feesPeak := license ready28 (by decide +kernel)
theorem certifiedPeak_29 : Licensed shape29 3 feesPeak := license ready29 (by decide +kernel)
theorem certifiedPeak_30 : Licensed shape30 3 feesPeak := license ready30 (by decide +kernel)
theorem certifiedPeak_31 : Licensed shape31 3 feesPeak := license ready31 (by decide +kernel)
theorem approvedPeak {L : Layers (value 11431922)} {s : ℕ}
    (h : Ticketed L (Iris71.Geo.Prices 5135242 (bp0::peakLane)) s) :
    Ticketed L (available feesPeak) s :=
  from_prices (by decide +kernel) (by decide +kernel) h

end Iris71.Certificate.Corridor
noncomputable section
namespace Iris71.Certificate.Corridor
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open Iris71.Geo Iris71.Geo.DivisorBox
open scoped Classical

variable {N : Net Ω (Fin 5)} {G C s w M h j n D b₀ : ℕ} {t : ℚ}
variable {rows : Layers (value M)} {H F : R}
variable {fees : List (ℕ × ℕ)} {p : Shape}
local notation "unitC" => Atlas71.Physical.factor

structure EnhancedRates (w : ℕ) (fees : List (ℕ × ℕ)) : Prop where
  cut0 : Licensed shape0 w fees
  cut1 : Licensed shape1 w fees
  cut2 : Licensed shape2 w fees
  cut3 : Licensed shape3 w fees
  cut4 : Licensed shape4 w fees
  cut5 : Licensed shape5 w fees
  cut6 : Licensed shape6 w fees
  cut7 : Licensed shape7 w fees
  cut8 : Licensed shape8 w fees
  cut9 : Licensed shape9 w fees
  cut10 : Licensed shape10 w fees
  cut11 : Licensed shape11 w fees
  cut12 : Licensed shape12 w fees
  cut13 : Licensed shape13 w fees
  cut14 : EnhancedLicensed shape14 3 fees
  cut15 : EnhancedLicensed shape15 3 fees
  cut16 : Licensed shape16 3 fees
  cut17 : Licensed shape17 3 fees
  cut18 : Licensed shape18 3 fees
  cut19 : Licensed shape19 3 fees
  cut20 : EnhancedLicensed shape20 3 fees
  cut21 : Licensed shape21 3 fees
  cut22 : Licensed shape22 3 fees
  cut23 : Licensed shape23 3 fees
  cut24 : Licensed shape24 3 fees
  cut25 : Licensed shape25 3 fees
  cut26 : Licensed shape26 3 fees
  cut27 : Licensed shape27 3 fees
  cut28 : Licensed shape28 3 fees
  cut29 : Licensed shape29 3 fees
  cut30 : Licensed shape30 3 fees
  cut31 : Licensed shape31 3 fees

set_option backward.isDefEq.respectTransparency false in
theorem Meter.enhanced_bounded (m : Meter N h b₀ rows) (pr : Presented N (3*h*b₀))
    (hs : value (s+215100)*88024 < 6499) (ht : Ticketed rows (available fees) s)
    (hd : G ≤ b₀*(w*h)) (rate : EnhancedRates w fees) (hq : Weigh N G (3*h*b₀)) :
    Bounded N (value (s+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  refine ⟨hq,?_,?_,?_⟩
  · by_contra he
    apply rate.cut0.excludes m.pos m.scale ht
    intro i hi hr j hj
    rw [m.scale] at hj
    have ht' : value (s+215100)*unitC (3*h*b₀) < (↑(b₀*(i+1):ℕ):ℚ) := by
      have hj' := (le_add_of_nonneg_right (show 0 ≤ (j:ℚ)*(w*h:ℕ) by positivity)).trans_lt hj
      have hh' := mul_lt_mul_of_pos_left hj' (show 0 < (b₀:ℚ) by exact_mod_cast m.step)
      unfold Atlas71.Physical.factor
      push_cast at hh' ⊢
      linarith only [hh']
    have hn : N.V (b₀*(i+1)) ≠ ⊥ := by
      intro h₁
      have he' := m.rank i hi
      rw [h₁,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at he'
      exact hr.not_ge he'
    obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exfalso
    apply he
    refine ⟨_,m.ceiling i hi,ht',f,hf,hne,?_⟩
    obtain ⟨a,b,c⟩ := (box_mem slots).mp (m.box _ hf)
    apply (box_mem slots).mpr
    refine ⟨a,b,fun k => (c k).trans ?_⟩
    fin_cases k <;> decide
  · intro F hf
    have cut0 := m.exclude ht hd hf rate.cut0
    have cut1 := m.exclude ht hd hf rate.cut1
    have cut2 := m.exclude ht hd hf rate.cut2
    have cut3 := m.exclude ht hd hf rate.cut3
    have cut4 := m.exclude ht hd hf rate.cut4
    have cut5 := m.exclude ht hd hf rate.cut5
    have cut6 := m.exclude ht hd hf rate.cut6
    have cut7 := m.exclude ht hd hf rate.cut7
    have cut8 := m.exclude ht hd hf rate.cut8
    have cut9 := m.exclude ht hd hf rate.cut9
    have cut10 := m.exclude ht hd hf rate.cut10
    have cut11 := m.exclude ht hd hf rate.cut11
    have cut12 := m.exclude ht hd hf rate.cut12
    have cut13 := m.exclude ht hd hf rate.cut13
    simp only [shape0,shape1,shape2,shape3,shape4,shape5,shape6,shape7,shape8,shape9,shape10,shape11,shape12,shape13] at cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
    rw [staticFee,jetArea,div_lt_iff₀ (by norm_num)]
    suffices 10 * jetCoef (wt (jetF slots) F) (wt (idxF slots) F) < 110*88024^2 by
      rw [div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
      exact_mod_cast this
    exact stallCuts cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8 cut9 cut10 cut11 cut12 cut13
  intro F hf
  have he : 3*h*b₀ ≤ b₀*(3*h) := by rw [Nat.mul_comm b₀]
  have cut16 := m.exclude ht he hf rate.cut16
  have cut14 := m.enhanced_exclude pr hs ht hf rate.cut14 cut16 (by decide) (by decide)
  have cut15 := m.enhanced_exclude pr hs ht hf rate.cut15 cut16 (by decide) (by decide)
  have cut17 := m.exclude ht he hf rate.cut17
  have cut18 := m.exclude ht he hf rate.cut18
  have cut19 := m.exclude ht he hf rate.cut19
  have cut20 := m.enhanced_exclude pr hs ht hf rate.cut20 cut16 (by decide) (by decide)
  have cut21 := m.exclude ht he hf rate.cut21
  have cut22 := m.exclude ht he hf rate.cut22
  have cut23 := m.exclude ht he hf rate.cut23
  have cut24 := m.exclude ht he hf rate.cut24
  have cut25 := m.exclude ht he hf rate.cut25
  have cut26 := m.exclude ht he hf rate.cut26
  have cut27 := m.exclude ht he hf rate.cut27
  have cut28 := m.exclude ht he hf rate.cut28
  have cut29 := m.exclude ht he hf rate.cut29
  have cut30 := m.exclude ht he hf rate.cut30
  have cut31 := m.exclude ht he hf rate.cut31
  simp only [shape14,shape15,shape16,shape17,shape18,shape19,shape20,shape21,shape22,shape23,shape24,shape25,shape26,shape27,shape28,shape29,shape30,shape31] at cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31

  have hindex : wt (idxF slots) F ≤ 2 * wt (jetF slots) F := by
    apply Finset.sup_le
    intro e he
    have hle : jetF slots e ≤ wt (jetF slots) F := Finset.le_sup (f := jetF slots) he
    refine le_trans ?_ (Nat.mul_le_mul_left 2 hle)
    unfold idxF jetF
    omega
  have r := billCuts hindex cut14 cut15 cut16 cut17 cut18 cut19 cut20 cut21 cut22 cut23 cut24 cut25 cut26 cut27 cut28 cut29 cut30 cut31
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2⟩

/-- Check the gate at the selected row using its membership in the certified lane. -/
theorem gate_of_chosen {j : Bin} {bins : List Bin} (hj : j ∈ bins)
    (h : bins.all (fun r => decide ((r.gap+215100)*88024 < 6499*100000000)) = true) :
    value (j.gap+215100)*88024 < 6499 := by
  have hh := of_decide_eq_true (List.all_eq_true.mp h j hj)
  change (↑(j.gap+215100 : ℕ) : ℚ)/100000000*88024 < 6499
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by norm_num)]
  exact_mod_cast hh

theorem chargesPeak : EnhancedRates 47 feesPeak := ⟨
  certifiedPeak_0,certifiedPeak_1,certifiedPeak_2,certifiedPeak_3,certifiedPeak_4,
  certifiedPeak_5,certifiedPeak_6,certifiedPeak_7,certifiedPeak_8,certifiedPeak_9,
  certifiedPeak_10,certifiedPeak_11,certifiedPeak_12,certifiedPeak_13,certifiedPeak_14,
  certifiedPeak_15,certifiedPeak_16,certifiedPeak_17,certifiedPeak_18,certifiedPeak_19,
  certifiedPeak_20,certifiedPeak_21,
  certifiedPeak_22,certifiedPeak_23,certifiedPeak_24,certifiedPeak_25,certifiedPeak_26,certifiedPeak_27,certifiedPeak_28,certifiedPeak_29,certifiedPeak_30,certifiedPeak_31⟩
theorem boundsPeak {L : Layers (value 11431922)}
    (m : Meter N h b₀ L) (pr : Presented N (3*h*b₀)) (hd : G ≤ b₀*(47*h)) (q : Weigh N G (3*h*b₀))
    (hL : Focus N firstProjection.π fourSlots (rest firstProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L)
    (hR : Focus N secondProjection.π fourSlots (rest secondProjection.o Atlas71.Physical.Revised.limits) (unitC (3*h*b₀)) 4 L) :
    ∃ i j, Located N (3*h*b₀) L (Prices 5135242 (bp0::peakLane)) (bp0::peakLane) i j ∧
      Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀) := by
  obtain ⟨i,j,a⟩ := locate firstPeak routePeak hL hR
  exact ⟨i,j,a,m.enhanced_bounded pr (gate_of_chosen a.chosen (by decide +kernel))
    (approvedPeak a.good) hd chargesPeak q⟩

end Iris71.Certificate.Corridor
end
end
