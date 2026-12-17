import ProximityPrize.SubmissionLower.Mix86Refine
import ProximityPrize.SubmissionLower.Z6969Pack0589
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.Z6969Pack0632

set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Koala6978.Mid80.Spread62
open Finset Polynomial
open K1_14 (L Shape Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966 _root_.Research6969
open scoped Classical

def shape : Shape := ⟨2978, 4145, 900, 491000⟩
def box : Fin 2 → ℕ := ![245500, 245500]

theorem excluded_of_bound {s : Shape} {U : Fin 2 → ℕ} {A nodes moment lo hi bound e a n h : ℕ}
    (lp : 0 < lo) (lower : lo ≤ h) (upper : h ≤ hi) (hiD : hi < 131071) (narrow : s.J < 131071 - hi)
    (ep : 0 < e) (ap : 0 < a)
    (wide : s.B * (131071 - lo) ≤ s.m * A)
    (full : 2 * 131071 * SpreadInterval.maxOrder s e < s.m * A)
    (cost : Nat.ble (ZSpreadFast.costSumF s.m s.B s.J A e a n lo hi) bound = true)
    (hlo : KoalaRect.rectDebit lo nodes moment U + KoalaRect.area U * (2 * lo) * bound
        < KoalaRect.area U * HelperWindowPrefix.volume (s.m * A) s.B s.J (131071 - lo))
    (hhi : KoalaRect.rectDebit hi nodes moment U + KoalaRect.area U * (2 * hi) * bound
        < KoalaRect.area U * HelperWindowPrefix.volume (s.m * A) s.B s.J (131071 - hi)) :
    PadeCutoff.excluded A h e a n s U nodes moment := by
  have hcost : SpreadInterval.costSum s A e a n lo hi ≤ bound := ZSpreadFast.costSum_le_of_fast cost
  apply SpreadInterval.excluded lp lower upper hiD narrow ap ep wide full
  unfold SpreadInterval.Positive; dsimp only
  exact ⟨(Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hlo,
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcost) _).trans_lt hhi⟩

def spShape_0 : Shape := ⟨2953, 4104, 900, 491000⟩
def nodes_0 : ℕ := 780113223614464
def moment_0 : ℕ := 7866172868362

private theorem node_cap_0 : P1_7_1.nodeRows spShape_0 ≤ nodes_0 := by
  have rank := P1_7_1_2.six_nodeRows spShape_0 (by decide) (by decide)
  have closed : 262144 * P1_7_1_2.sixPerNode (spShape_0.m - 2 * spShape_0.J) spShape_0.J = 6 * nodes_0 := by decide
  rw [closed] at rank
  omega

private theorem pole_cap_0 : P1_7_1.groupedPoleMoment spShape_0.B spShape_0.J ≤ moment_0 :=
  _root_.ZPoleFast.certified_of_fast 4104 900 7866172868362 (by decide) (by decide +kernel)

private theorem pos_0_lo1 : KoalaRect.rectDebit 2401 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2401) * 910876093
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179497) spShape_0.B spShape_0.J (131071 - 2401) := by decide +kernel
private theorem pos_0_hi1 : KoalaRect.rectDebit 2703 nodes_0 moment_0 box + KoalaRect.area box * (2 * 2703) * 910876093
    < KoalaRect.area box * HelperWindowPrefix.volume (spShape_0.m * 179497) spShape_0.B spShape_0.J (131071 - 2703) := by decide +kernel

private theorem from_fee_0 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) (e a n : ℕ)
    (ep : 0 < e) (ap : 0 < a)
    (full : 2 * 131071 * SpreadInterval.maxOrder spShape_0 e < spShape_0.m * 179497)
    (cost : (Nat.ble (ZSpreadFast.costSumF spShape_0.m spShape_0.B spShape_0.J 179497 e a n 2401 2703) 910876093) = true) :
    PadeCutoff.excluded 179497 h e a n spShape_0 box nodes_0 moment_0 := by
  exact excluded_of_bound (by decide) lower upper (by decide) (by decide) ep ap (by decide) full cost pos_0_lo1 pos_0_hi1

private theorem case62_13_44 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 13 44 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_14_45 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 14 45 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_15_46 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 15 46 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_16_47 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 16 47 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_17_48 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 17 48 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_18_49 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 18 49 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_19_50 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 19 50 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_20_51 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 20 51 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_21_52 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 21 52 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_22_53 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 22 53 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_23_54 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 23 54 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_24_55 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 24 55 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_25_56 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 25 56 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_26_57 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 26 57 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_27_58 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 27 58 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_28_59 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 28 59 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_29_60 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 29 60 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_30_61 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 30 61 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

private theorem case62_31_62 {h : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703) :
    PadeCutoff.excluded 179497 h 62 31 62 spShape_0 box nodes_0 moment_0 := by
  exact from_fee_0 lower upper _ _ _ (by decide) (by decide) (by decide) (by decide +kernel)

open K1_14_3 (SeedClosure)
open Pade.Native (Sep sheets)
open K1_14 (Seeds)

private noncomputable abbrev emb373 : Pade.Native.Sep →+* SeedClosure :=
  (separableClosure SeedField SeedClosure).val.toRingHom

private theorem lift_two373 {S:Finset Surface} {G:Pade.Row Pade.Native.Sep} (s o:Finset Pade.Native.Sep)
    (v:Pade.Native.Sep→Pade.Native.Sep) (dis:Disjoint s o)
    (hits:∀ z∈s,Pade.Native.sheets S z (v z) ∧ G.err v z=0)
    (miss:∀ z∈o,Pade.Native.sheets S z (v z) ∧ G.err v z≠0) :
    ∃ ys off : Finset SeedClosure, ∃ w : SeedClosure→SeedClosure,
      ys.card=s.card ∧ off.card=o.card ∧ Disjoint ys off ∧
      (∀ z∈ys,(∃ q∈S,K1_14_3.OnSeedFibre q z (w z)) ∧ (G.map emb373).err w z=0) ∧
      (∀ z∈off,(∃ q∈S,K1_14_3.OnSeedFibre q z (w z)) ∧ (G.map emb373).err w z≠0) := by
  classical
  let emb : Pade.Native.Sep →+* SeedClosure := (separableClosure SeedField SeedClosure).val.toRingHom
  let velocity (z : SeedClosure) := if H : ∃ y, emb y = z then emb (v H.choose) else 0
  have atPoint (y:Pade.Native.Sep) : velocity (emb y) = emb (v y) := by
    have H : ∃ z, emb z = emb y := ⟨y, rfl⟩
    simp only [velocity, dite_eq_left H, emb.injective H.choose_spec]
  have lift (z : Pade.Native.Sep) :
      (G.map emb373).err velocity (emb z) =
        emb (G.err v z) := by
    change (G.map emb).err velocity (emb z) = emb (G.err v z)
    simp only [Pade.Row.err, Pade.Row.map, atPoint, map_sub, map_mul, eval_map_apply]
  refine ⟨s.image emb,o.image emb,velocity,card_image_of_injective _ emb.injective,
    card_image_of_injective _ emb.injective,?_,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro z hz ho
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,eq⟩ := mem_image.mp ho
    exact Finset.disjoint_left.mp dis hx (emb.injective eq ▸ hy)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [lift,atPoint,(hits z hz).2,map_zero]
    exact ⟨(Pade.Native.sheets_iff S z (v z)).mp (hits z hz).1,rfl⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [lift,atPoint]
    exact ⟨(Pade.Native.sheets_iff S z (v z)).mp (miss z hz).1,
      (map_ne_zero_iff emb emb.injective).mpr (miss z hz).2⟩

theorem classify62_aux {h c amax : ℕ} (lower : 2401 ≤ h) (upper : h ≤ 2703)
    {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L) (S : Finset Surface) (live : S.Nonempty)
    (geo : ∀ q ∈ S, Parent q)
    (pass : ∀ q ∈ S, TerminalBanks.Pass Crt word 179497 shape q)
    {f : Equation} (whole : ProjectedProduct S f) (deg : 62 ≤ f.natDegree) (tight:2*c<62)
    (cases:∀ {f:Equation},ProjectedProduct S f → 62≤f.natDegree →
      ∀ a z:ℕ,1≤a → a≤12 → a≤z → z≤31 → (amax<a ∨ c<z) → Mix86.Blocked S 62 a z) :
    ∃ G : Pade.Row SeedField, G.primitive ∧ G.graphDegree ≤ amax ∧
      Pade.Controls (G.map (algebraMap SeedField Pade.Native.Sep)) (Pade.Native.sheets S) c := by
  have left (a : ℕ) (lo : 12 < a) (hi : a ≤ 31) :
      PadeCutoff.excluded 179497 h 62 a (62 - 31 + a) spShape_0 box nodes_0 moment_0 := by
    interval_cases a
    · exact case62_13_44 lower upper
    · exact case62_14_45 lower upper
    · exact case62_15_46 lower upper
    · exact case62_16_47 lower upper
    · exact case62_17_48 lower upper
    · exact case62_18_49 lower upper
    · exact case62_19_50 lower upper
    · exact case62_20_51 lower upper
    · exact case62_21_52 lower upper
    · exact case62_22_53 lower upper
    · exact case62_23_54 lower upper
    · exact case62_24_55 lower upper
    · exact case62_25_56 lower upper
    · exact case62_26_57 lower upper
    · exact case62_27_58 lower upper
    · exact case62_28_59 lower upper
    · exact case62_29_60 lower upper
    · exact case62_30_61 lower upper
    · exact case62_31_62 lower upper
  have fits : TerminalBanks.inside spShape_0 shape := by unfold TerminalBanks.inside; decide
  have width : spShape_0.B * (131071 - h) ≤ spShape_0.m * 179497 :=
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left lower 131071)).trans (by decide)
  classical
  let emb:K1_14.L→+*SeedField := ((algebraMap Seeds SeedField).comp MvPolynomial.C).comp
    (algebraMap K1_14.L K1_14.FX)
  have : Infinite SeedField:=Infinite.of_injective emb emb.injective
  have : Infinite Sep:=Infinite.of_injective (algebraMap SeedField Sep) (algebraMap SeedField Sep).injective
  obtain ⟨f0,pts,w,pf,size,allSheets⟩:=Pade.Native.projected_sheets S live geo
  have cov:62≤pts.card:=deg.trans_eq ((NearTerminal.same_degree whole pf).trans size.symm)
  obtain ⟨T,sub,n⟩:=exists_subset_card_eq cov
  have initial:∃ (s:Finset Sep) (v:Sep→Sep),s.card=62 ∧ ∀y∈s,sheets S y (v y):=
    ⟨T,w,n,fun y hy=> allSheets y (sub hy)⟩
  obtain ⟨F,fp,degree,ctrl⟩ := Pade.global_of_local (sheets S) 62 c amax tight initial (by
    intro s v se pts2
    obtain ⟨l,lp,upperL,⟨G,t,gp,subt,gdeg,kept,gh⟩,_⟩:=Pade.interpolation_alternatives s v (by omega)
    let away:=Pade.misses G v s
    let onSet:=s \ away
    have outside:away ⊆ s \ t:=by
      intro x hx
      obtain ⟨xs,no⟩:=mem_filter.mp hx
      exact mem_sdiff.mpr ⟨xs,fun xt=>no (gh x xt)⟩
    have awaySub:away⊆s:=outside.trans sdiff_subset
    have count := card_le_card outside
    have eq:=card_sdiff_add_card_eq_card subt
    have bound:away.card+G.graphDegree≤31:=by omega
    have tot:onSet.card+away.card=s.card:=card_sdiff_add_card_eq_card awaySub
    have hits:∀y∈onSet, sheets S y (v y) ∧ G.err v y=0:=by
      intro y hy
      obtain ⟨m,h⟩:=mem_sdiff.mp hy
      refine ⟨pts2 y m,?_⟩
      by_contra ng
      exact h (mem_filter.mpr ⟨m,ng⟩)
    have miss : ∀y∈away,sheets S y (v y) ∧ G.err v y≠0:=by
      intro y hy
      exact ⟨pts2 y (awaySub hy),(mem_filter.mp hy).2⟩
    have dis:Disjoint onSet away:=Finset.disjoint_left.mpr fun _ hy hn => (mem_sdiff.mp hy).2 hn
    obtain ⟨ys,out,u,sn,onum,apart,good,bad⟩:=lift_two373 onSet away v dis hits miss
    refine ⟨G,gp,?_⟩
    change G.graphDegree ≤ amax ∧ away.card+G.graphDegree≤c
    have ap:1≤G.graphDegree:=by unfold Pade.Row.graphDegree; omega
    by_contra fail
    have issue : amax<G.graphDegree ∨ c<away.card+G.graphDegree:=by omega
    have block:Mix86.Blocked S 62 G.graphDegree (away.card+G.graphDegree):=by
      by_cases high:12<G.graphDegree
      · exact Mix86.blocked_of_excluded (by omega) (by omega) (by change h<2130706433;omega)
          Crt word box fits (by decide) (by decide) (by decide) (by decide) width node_cap_0 pole_cap_0
          geo pass whole (by decide) deg
          (by omega : 62-31+G.graphDegree ≤ 62-(away.card+G.graphDegree)+G.graphDegree) (left _ high (by omega))
      · exact cases whole deg _ _ ap (by omega) (by omega) bound issue
    exact block (G.map emb373) ((G.primitive_map _).mpr gp) (Pade.Row.degree_map _ G)
      ys out u (by omega) (by omega) apart good bad)
  obtain ⟨G,gp,sz,gc⟩:=Pade.descend_control (K:=SeedField) (sheets S) 62 c tight initial
    (fun σ _ _ h=>Pade.Native.stable S σ h) fp ctrl
  exact ⟨G,gp,sz.le.trans degree,gc⟩

end Koala6978.Mid80.Spread62
