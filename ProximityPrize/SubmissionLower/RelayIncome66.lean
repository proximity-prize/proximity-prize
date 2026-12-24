import ProximityPrize.SubmissionLower.RelayConvert66

/-! Take successive complements in the Plücker supply. The preserved leading
columns give independent rows. At most a full cap of columns is lost per step. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section
open scoped Classical Polynomial BigOperators
open K1 (K)
open K1_13_4
open K1_13_4_4 (multiples mem_multiples)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.StaticDiff (b7000 zCoeff)
open Koala7000.FloorBeforeFrob (coeff_zCoeff)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder Contact
open Koala7054.Columns.Tight (bank66 credit paid66 relayRank volume66)
open RelayCap66Slots
open Module Finset
variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {y W n b : ℕ} {U : Submodule L Source2}

def Spectrum66 (y : ℕ) {s : K → Polynomial K} (P : K1_13.PoleData Γ s) (cut total : ℕ) : Prop :=
  ∃ r : ℕ → ℕ, total ≤ ∑ t ∈ range (cut+1), r t ∧
    ∀ t ≤ cut, ∃ e : Fin (r t) → GenericRow, LinearIndependent GenericX e ∧
      ∀ i, e i ∈ layerSpan y P t

private def z66 (j : ℕ) : Poly4 →ₗ[BaseField] Poly4 where
  toFun := zCoeff j
  map_add' p q := by
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_add,coeff_zCoeff,coeff_zCoeff,coeff_zCoeff,MvPolynomial.coeff_add]
    split <;> simp
  map_smul' c p := by
    change zCoeff j (c • p) = c • zCoeff j p
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.smul_eq_C_mul,MvPolynomial.smul_eq_C_mul,coeff_zCoeff,
      MvPolynomial.coeff_C_mul,MvPolynomial.coeff_C_mul,coeff_zCoeff]
    split <;> simp

private theorem leading66 {ι : Type} [Fintype ι] {f : ι → Source2}
    (hc : LinearIndependent BaseField (fun i j => col (f i) (j : Fin (y+1)))) :
    LinearIndependent GenericX (fun i => row66 (chooseQ (f i))) := by
  have hq : LinearIndependent BaseField (fun i => chooseQ (f i)) := by
    apply LinearIndependent.of_comp (LinearMap.pi fun j : Fin (y+1) => z66 j)
    exact hc
  exact hq.map' (MvPolynomial.rename coord66).toLinearMap
    (LinearMap.ker_eq_bot.mpr (MvPolynomial.rename_injective coord66 coord66_inj))

private def level66 (M : P1.ModelAt 35619 u del) (U : Submodule L Source2) (y W n : ℕ) :=
  finrank L ↥(shelf M U 6820 2270 y W n)

private theorem level_zero66 (hn : W ≤ n) : level66 M U y W n = 0 := by
  have h : shelf M U 6820 2270 y W n = ⊥ :=
    pool_gone (by have : b7000 = 131071 := rfl; omega) hn
  rw [level66,h,finrank_bot]

private theorem complement66 {𝕂 V₁ : Type} [Field 𝕂] [AddCommGroup V₁] [Module 𝕂 V₁]
    (U W : Submodule 𝕂 V₁) [Module.Finite 𝕂 U] :
    ∃ f : Fin (finrank 𝕂 U - finrank 𝕂 ↥(U ⊓ W)) → V₁,
      (∀ i, f i ∈ U) ∧ (∀ i, f i ≠ 0) ∧
      ∀ c : Fin (finrank 𝕂 U - finrank 𝕂 ↥(U ⊓ W)) → 𝕂,
        (∑ i, c i • f i) ∈ W → ∀ i, c i = 0 := by
  let U₀ := W.comap U.subtype
  obtain ⟨T,hT⟩ := U₀.exists_isCompl
  have hz := (Submodule.equivMapOfInjective U.subtype U.subtype_injective U₀).finrank_eq
  dsimp only [U₀] at hz
  rw [Submodule.map_comap_subtype] at hz
  rw [←Submodule.finrank_add_eq_of_isCompl hT,←hz,Nat.add_sub_cancel_left]
  let B := finBasis 𝕂 T
  let f := fun i => U.subtype (T.subtype (B i))
  refine ⟨f,fun _ => Subtype.property _,?_,?_⟩
  · intro i he
    apply B.linearIndependent.ne_zero i
    apply T.subtype_injective
    apply U.subtype_injective
    rw [map_zero,map_zero]
    exact he
  · intro c hc
    apply (Fintype.linearIndependent_iff.mp B.linearIndependent c)
    apply T.subtype_injective
    rw [map_zero]
    apply Submodule.disjoint_def.mp hT.disjoint _ _ (Subtype.property _)
    change U.subtype (T.subtype _) ∈ W
    simp only [map_sum,map_smul]
    exact hc

private theorem slice66 (hy : y ≤ 70000) (hi : M.overhead ≤ 446)
    {P : K1_13.PoleData Γ F.scalar} (hz : P.z = fun γ => K1_13.embed (M.label γ))
    (pay : ∀ r, ∀ R ∈ shelf M U 6820 2270 y W r, R ≠ 0 →
      ∀ γ ∈ Γ, reserve (liftIdeal (mark M F γ)) 47729 (3*M.overhead.toNat) r (entry R))
    (hn : n ≤ 901083706) :
    ∃ e : Fin (level66 M U y W n - level66 M U y W (n+1)) → GenericRow,
      LinearIndependent GenericX e ∧ ∀ i, e i ∈ layerSpan y P (901083706-n) := by
  by_cases hh : W ≤ n
  · rw [level_zero66 hh,Nat.zero_sub]
    exact ⟨fun _ => 0,linearIndependent_empty_type,fun i => Fin.elim0 i⟩
  have hl : n < W := by omega
  let activeSpace := shelf M U 6820 2270 y W n
  let k := b7000+M.overhead.toNat
  let nextSpace := Amb 6820 2270 y k (W-(n+1))
  have sub : activeSpace ≤ Amb 6820 2270 y k (W-(n+1)+1) := by
    rw [show W-(n+1)+1=W-n by omega]
    exact inf_le_left
  have hu : Module.Finite L activeSpace := Koala7000.Anchor25Q.finite_submodule_triWeighted _ sub
  have reps := @complement66 L Source2 _ _ _ activeSpace nextSpace hu
  have he : activeSpace ⊓ nextSpace = shelf M U 6820 2270 y W (n+1) := shelf_next hl
  rw [he] at reps
  obtain ⟨f,hs,hne,ht⟩ := reps
  have hf : LinearIndependent BaseField (fun i j => col (f i) (j : Fin (y+1))) :=
    free_col (fun i => sub (hs i)) ht
  refine ⟨_,leading66 hf,fun i => ?_⟩
  exact in_layer66 (chosen (hs i).1 (pay n _ (hs i) (hne i))) hn hy hi hz

private theorem slice_bound66 {s : K → Polynomial K} {P : K1_13.PoleData Γ s}
    {r t : ℕ} (hs : ∃ e : Fin r → GenericRow, LinearIndependent GenericX e ∧
      ∀ i, e i ∈ layerSpan y P t) :
    r ≤ (y+1)*7337760256 := by
  have dvd : layerSpan y P t ≤ multiples ((1:GenericRow)^0) := by
    intro Q _
    exact mem_multiples.mpr (by simp)
  have hb : r ≤ RelayCap66Quotient.jointSlots 0 0 (y+1) := by
    refine RelayCap66Quotient.project (D:=1) (n:=0) one_ne_zero hs dvd ?_ (by decide)
    intro Q hn hm
    simp only [pow_zero,one_mul] at hm ⊢
    have cap := layerSpan_caps hm
    exact ⟨by simpa using (show jetTotal Q ≤ 6820 from cap.1.1),
      by simpa using (show jetIndex Q ≤ 2270 from cap.1.2.1),Nat.sub_le _ _⟩
  rw [show (7337760256 : ℕ) = 5686*1136^2 by decide,←Nat.mul_assoc]
  exact hb

theorem spectrum66 (F : P1.FamilyAt 178798 M Γ) (lo : 261 ≤ M.overhead) (hi : M.overhead ≤ 446)
    {P : K1_13.PoleData Γ F.scalar} (hz : P.z = fun γ => K1_13.embed (M.label γ))
    (hy : y ≤ 70000) (pay : paid66 y) (room : b ≤ min (credit y) 901083706) :
    Spectrum66 y P (901083706-b) (relayRank y b) := by
  obtain ⟨U,initial,deep⟩ := bank66 F lo hi pay
  rw [volume66] at initial
  let W := 5017*178798+M.overhead.toNat*(6820+2270)
  let d := level66 M U y W
  let r := fun t => d (901083706-t) - d (901083706-t+1)
  have hb : b ≤ 901083706 := (le_min_iff.mp room).2
  have hw : W ≤ 901083706 := by unfold W; omega
  have start : (y+1)*7337760256*credit y < d 0 := initial
  have shift (i : ℕ) (hi' : i ≤ b) : d 0 ≤ d i + (y+1)*7337760256*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hd : d i - d (i+1) ≤ (y+1)*7337760256 :=
        slice_bound66 (slice66 hy hi hz deep (show i ≤ 901083706 by omega))
      specialize ih (by omega)
      rw [Nat.mul_succ]
      omega
  have bottom : relayRank y b ≤ d b := by
    have h := shift b le_rfl
    have hbc := Nat.mul_le_mul_left ((y+1)*7337760256) (le_min_iff.mp room).1
    unfold relayRank
    rw [Nat.mul_sub]
    omega
  have sum (t : ℕ) (ht : t ≤ 901083706) :
      d (901083706-t) ≤ ∑ j ∈ range (t+1), r j := by
    induction t with
    | zero =>
      have hz' : d (901083706-0) = 0 := level_zero66 (by omega)
      rw [hz']
      exact Nat.zero_le _
    | succ t ih =>
      specialize ih (by omega)
      rw [Finset.sum_range_succ]
      have hr : r (t+1) = d (901083706-(t+1)) - d (901083706-t) := by
        dsimp only [r]
        rw [show 901083706-(t+1)+1=901083706-t by omega]
      rw [hr]
      omega
  refine ⟨r,?_,fun t ht => ?_⟩
  · have he := sum (901083706-b) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hb] at he
    exact bottom.trans he
  · have ht' : t ≤ 901083706 := ht.trans (Nat.sub_le _ _)
    have hs := slice66 hy hi hz deep (show 901083706-t ≤ 901083706 from Nat.sub_le _ _)
    rw [Nat.sub_sub_self ht'] at hs
    exact hs

end
end Koala7054.Layer
#print axioms Koala7054.Layer.spectrum66
