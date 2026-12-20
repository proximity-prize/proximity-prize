import ProximityPrize.SubmissionLower.QuotCost7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt
  otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add
  hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2 physical2
  evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

open Koala7000.Anchor25Q (toPoly5 coeff_toPoly5 coeff_toPoly4 toPoly5_ne_zero)

open Koala7000.Plucker (triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank)

open Koala6979.Solve09.Order2Peel (seedSlice2 jetCoeff_seedSlice2)
open Koala7000.TriNodeRank (LocalTri localTrunc coeff_localTrunc localCenter localShear localOrdContact
  triOrdContact_finrank_eq)
open Koala7000.Anchor25Q (localJetToSource localCenter_comp localCenter_zero localCenter_preserves_triSupport
  fwdLocal fwdToShear shearToFwd shearToFwd_fwdToShear fwdToShear_comp_fwdLocal localTrunc_eq_zero_iff
  fwdLocal_range_finrank_eq)

open Koala7000.Anchor25Q (finite_localTri)


def R (x : Box) : ℕ := triCount x.d x.r x.r 0
def Dsum (x : Box) : ℕ := triDegreeSum x.d x.r x.r 0
def Jsum (x : Box) : ℕ := triIndexSum x.d x.r x.r 0
def mass (x : Box) (k W : ℤ) : ℤ := (area x : ℤ)*(W*R x - k*Dsum x + Jsum x)

lemma mass_lower (x : Box) (k W : ℕ) :
    mass x k W ≤ Module.finrank L (Weighted x k W) := by
  simpa [mass,area,R,Dsum,Jsum,Weighted] using
    (triWeightedAmbient_finite_and_finrank x.d x.r x.r 0 x.a x.b k W).2

lemma finite_weighted (x : Box) (k W : ℕ) : Module.Finite L (Weighted x k W) :=
  (triWeightedAmbient_finite_and_finrank _ _ _ _ _ _ _ _).1

def wlen (k W : ℕ) (m : Idx3) := W + jetOrder2 m - grade2 m * k

def Labels (x : Box) (k W : ℕ) :=
  Ind x × ((m : ↥(spatial x)) × Fin (wlen k W m.1))

lemma mass_upper (x : Box) (k W : ℕ) (h : k*x.d ≤ W) :
    (Module.finrank L (Weighted x k W) : ℤ) ≤ mass x k W := by
  let Id := Ind x × ((m : ↥(spatial x)) × Fin (wlen k W m.1))
  let ev : Weighted x k W →ₗ[L] (Id → L) :=
    { toFun := fun P i => coeffAt2 P.1 i.2.1.1 i.2.2.1 (index i.1)
      map_add' := fun _ _ => by funext i;simp [coeffAt2]
      map_smul' := fun _ _ => by funext i;simp [coeffAt2,smul_eq_mul] }
  have hinj : Function.Injective ev := by
    intro P Q he
    apply Subtype.ext;apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a
    apply MvPolynomial.ext;intro s
    by_cases hs : triWeightedEligible x.d x.r x.r 0 x.a x.b k W m a s
    · obtain ⟨i,rfl⟩ := index_exists (x := x) hs.2.1
      have ha : a < wlen k W m := by
        have := hs.2.2
        unfold wlen;omega
      exact congrFun he ⟨i,⟨m,mem_triSupportFinset.mpr hs.1⟩,⟨a,ha⟩⟩
    exact (P.2 m a s hs).trans (Q.2 m a s hs).symm
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  have hc : Module.finrank L (Id → L) = area x * ∑ m ∈ spatial x, wlen k W m := by
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_self,sum_const,card_univ,smul_eq_mul,mul_one]
    simp only [Id,area,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,univ_eq_attach]
    rw [Finset.sum_attach (spatial x) (wlen k W)]
  rw [hc] at hr
  refine le_trans (Int.ofNat_le.mpr hr) ?_
  rw [Nat.cast_mul,Nat.cast_sum,mass]
  have hn : (∑ m ∈ spatial x, (wlen k W m : ℤ)) =
      (W : ℤ)*R x - (k : ℤ)*Dsum x + Jsum x := by
    have ht : ∀ m ∈ spatial x, (wlen k W m : ℤ) =
        (W : ℤ) - (k : ℤ)*grade2 m + jetOrder2 m := by
      intro m hm
      have hd : grade2 m ≤ x.d := (mem_triSupportFinset.mp hm).1
      have hk := (Nat.mul_le_mul_left k hd).trans h
      rw [wlen,Nat.cast_sub (by rw [Nat.mul_comm];omega)]
      push_cast;ring
    rw [sum_congr rfl ht,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
      ←Finset.mul_sum,←Nat.cast_sum,←Nat.cast_sum]
    rw [spatial,card_triSupportFinset]
    unfold grade2 jetOrder2
    rw [sum_deg_triSupportFinset,sum_idx_triSupportFinset,R,Dsum,Jsum,mul_comm _ (W : ℤ)]
  rw [hn]

lemma finite_below {U V : Submodule L Source2} [Module.Finite L V] (hu : U ≤ V) :
    Module.Finite L U := by
  exact Submodule.finiteDimensional_of_le (K := L) (V := Source2) (S₁ := U) (S₂ := V) hu

lemma Charged.inter {x : Box} {U V : Submodule L Source2} {a b : ℤ}
    (hU : Charged x U a) (hV : Charged x V b) : Charged x (U ⊓ V) (a+b) := by
  intro T _ ht
  letI : Module.Finite L ↥(T ⊓ U : Submodule L Source2) := finite_below inf_le_left
  rw [←inf_assoc]
  have hf := hU T ht
  have hg := hV (T ⊓ U) (le_trans inf_le_left ht)
  omega

lemma Charged.sum {x : Box} {ι : Type} {S : Finset ι} {U : ι → Submodule L Source2}
    {b : ι → ℤ} (h : ∀ i ∈ S, Charged x (U i) (b i)) :
    Charged x (⨅ i ∈ S, U i) (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty =>
    have ht : (⨅ i ∈ (∅ : Finset ι), U i) = ⊤ := by simp
    rw [ht,sum_empty]
    intro T _ hf;rw [inf_top_eq,sub_self]
  | insert i S hi ih =>
    rw [Finset.iInf_insert,Finset.sum_insert hi]
    exact (h i (by simp)).inter (ih (fun j hj => h j (mem_insert_of_mem hj)))



lemma partner {x y : Box} {k W W2 : ℕ} {P : Source2} {T : Submodule L Source2}
    {cost : ℤ} (hp : Prim P) (hx : box (toBase P) = x) (hk : 1 ≤ k)
    (hw : W ≤ W2 + ht k P) (h2 : k*(y-x).d ≤ W2) (hT : Charged y T cost)
    (hg : mass (y-x) k W2 + cost < mass y k W) :
    ∃ Q ∈ Weighted y k W, Q ∈ T ∧ ¬ toBase P ∣ toBase Q := by
  let V := Weighted y k W
  let B := Weighted (y-x) k W2
  let f := (LinearMap.mulLeft L P).comp B.subtype
  letI : Module.Finite L V := finite_weighted _ _ _
  letI : Module.Finite L B := finite_weighted _ _ _
  have hc := hT V (fun _ h => weighted_rect h)
  by_contra! hh
  have hsub : V ⊓ T ≤ LinearMap.range f := by
    rintro Q ⟨hq,hq'⟩
    by_cases hq0 : Q = 0
    · exact ⟨0,by rw [map_zero,hq0]⟩
    obtain ⟨G,hg1,he⟩ := gauss hp (rect_iff.mp (weighted_rect hq)).1 (hh Q hq hq')
    have hg0 : G ≠ 0 := fun h => hq0 (by rw [he,h,mul_zero])
    have hb : P*G ∈ Weighted y k W := he ▸ hq
    have hf := cofactor hk hp.1 hg1 (prim_ne hp) hg0 hb
    rw [hx] at hf
    have hm : G ∈ B := by
      have hlt := ht_lt hk hg0 hf
      exact mem_weighted hk (weighted_rect hf) (by omega)
    exact ⟨⟨G,hm⟩,he.symm⟩
  have hle : Module.finrank L ↥(V ⊓ T : Submodule L Source2) ≤ Module.finrank L B :=
    (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le _)
  have hv : mass y k W ≤ Module.finrank L V := mass_lower _ _ _
  have hb : (Module.finrank L B : ℤ) ≤ mass (y-x) k W2 := mass_upper _ _ _ h2
  omega


end
end Koala7034
