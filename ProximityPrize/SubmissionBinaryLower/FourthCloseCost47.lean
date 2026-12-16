import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPencilData47
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X




open B6407NativeLabelAssembly BCHKSSubstitutionVanish
open B6407HybridP64 (arklibBoundPowQ)
namespace Pay47

private theorem cost {q:ℕ} (hq : q=1 ∨ q=2) :
    max (q:ℚ) (arklibBoundPowQ q 1 q) ≤ ((6200000*q:ℕ):ℚ) := by
  rcases hq with rfl|rfl <;>
    norm_num [max_le_iff, arklibBoundPowQ, B6401Params.N,B6401Params.wY,B6407HybridP64.A]

private theorem ordinary47 {u₀ u₁ : I→ K} {q : ℕ} {S : Finset K}
    {P : K→ K[X]} {Az : K→ Finset I} (hq : q=1 ∨ q=2)
    (R D E : K[X]) (rn : R ≠ 0)
    (fits : ∀z∈S, R*P z=D+C (z^q)*E) : SliceTicket u₀ u₁ q S P Az (6200000*q) := by
  let T : K[X][X] := D.map C + C (X^q)* E.map C
  let Q : K[X][X][X] := C (R.map C)*X-C T
  have one : Q.coeff 1 = R.map C := by simp [Q,coeff_sub,coeff_C]
  have zero : Q.coeff 0 = -T := by simp [Q,coeff_sub]
  refine .ordinary Q 1 q ?_ ?_ ?_ ?_ (cost hq)
  · intro l
    rw [l,coeff_zero] at one
    exact rn ((Polynomial.map_eq_zero_iff (RingHom.injective _) ).mp one.symm)
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le.trans (by simp))
    · simp
  · intro j x
    rcases Nat.eq_zero_or_pos j with rfl|jp
    · rw [zero, coeff_neg, natDegree_neg]
      dsimp only [T]
      rw [coeff_add, coeff_C_mul, coeff_map, coeff_map]
      apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · exact natDegree_mul_le.trans (by simp)
    · by_cases eq : j=1
      · rw [eq, one,coeff_map]
        simp
      · have d : Q.natDegree≤1 := (natDegree_sub_le _ _).trans
          (max_le (natDegree_mul_le.trans (by simp)) (by simp))
        rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j)]
        simp
  · intro z hz
    have comp : ((Polynomial.evalRingHom z).comp (C : K →+* K[X])) = RingHom.id K := by
      ext k
      simp
    simp [triEval,specializeZ,Q,T,Polynomial.map_map,comp,fits z hz]


theorem pool_curve_cost47 {α:Type} [DecidableEq α] {u₀ u₁ : I→ K} {q : ℕ} {S V : Finset K}
    {P : K→ K[X]} {Az : K→ Finset I} (hq : q=1 ∨ q=2)
    (sub:V⊆S) (rate cap:ℕ) (hcap:rate+600000000000000000≤ cap) (loss:S.card≤ V.card+rate+30000000000000000)
    (index:K→α) (size:(V.image index).card≤90000010000)
    (hit:∀y∈V,∃R D E:K[X],R≠0 ∧ ∀z∈V,index z=index y→ R*P z=D+C (z^q)*E) :
    FamilyPayment u₀ u₁ q S P Az (cap*q) := by
  classical
  let J := V.image index
  let e := (Fintype.equivFin (↥J)).symm
  let part := fun i => V.filter (fun z => index z = (e i).val)
  refine ⟨S\V,_,part,fun _=>6200000*q,?_,?_,?_,?_⟩
  · intro i
    exact (Finset.filter_subset _ _).trans sub
  · intro z hz
    by_cases v : z∈V
    · let j : J := ⟨index z,Finset.mem_image_of_mem index v⟩
      have eq : e (e.symm j)=j := e.apply_symm_apply _
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e.symm j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨v,?_⟩⟩)
      rw [eq]
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,v⟩)
  · intro i
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp (e i).property
    obtain ⟨R,D,E,rn,fit⟩ := hit y hy
    apply ordinary47 hq R D E rn
    intro z hz
    obtain ⟨vz,ez⟩ := Finset.mem_filter.mp hz
    exact fit z vz (ez.trans eq.symm)
  · have j := Finset.card_sdiff_add_card_eq_card sub
    have sz : Fintype.card (↥J)≤90000010000 := by simpa using size
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    rcases hq with rfl|rfl <;> omega

end Pay47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

theorem pinnedRate47 (hq:q=1∨q=2) (win:ResidualWindow g) (hs:S.Nonempty)
    (clean : ∀z∈S,N47.Clean g z)
    (rate:ℕ)
    (lab : ((∀z∈S,Labels47 g P Az (@GTame47) z) ∧ rate=1700000000000000000) ∨
      ((∀z∈S,Labels47 g P Az (@AbInput47) z) ∧ rate=280000000000000000)) :
    ∃f:Family47 S q,f.Hard∧f.Wider∧(f.GHard47∨f.AbHard47)∧∃w:f.Rich, ∃x:Pin f w g P Az,
    ((∀z h, ∃s : KerD45Syzygy (x.d z h).D, GTame47 s) ∧ rate=1700000000000000000) ∨
    ((∀z h, ∃s : KerD45Syzygy (x.d z h).D, AbInput47 s) ∧ rate=280000000000000000) := by
  have start : ∃ T:KerD45Data → Prop, (((∀D,T D→∃s:KerD45Syzygy D,GTame47 s) ∧ rate=1700000000000000000) ∨
      ((∀D,T D→∃s:KerD45Syzygy D,AbInput47 s) ∧ rate=280000000000000000)) ∧ ∃ f : Family47 S q, f.Hard ∧ f.Wider ∧ (f.GHard47∨f.AbHard47) ∧
      ∃ r : f.Rich,∀z∈S,∃d:NativeAt g z (P z) (Az z),
      T d.D ∧ f.a z=d.D.gj 2 ∧ f.H*f.b z=d.D.gj 1 ∧ f.c z=d.D.gj 0 ∧
      r.M0 z=Mi d.D 0 ∧ r.M1 z=Mi d.D 1 ∧ r.M2 z=Mi d.D 2 ∧ r.P z=d.D.P ∧
      f.H=loc (nativeHighSites d.D) := by
    rcases lab with ⟨gl,bud⟩|⟨al,bud⟩
    · obtain ⟨f,h,b,l,r,m⟩:=nativeHardG47 (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:KerD45Syzygy D, GTame47 s)
        (fun z hz => by obtain ⟨d,s,t⟩:=gl z hz; exact ⟨d,s,t.1,s,t⟩)
      exact ⟨(fun D=>∃s:KerD45Syzygy D, GTame47 s), .inl ⟨fun _ x=>x,bud⟩,f,h,b,.inl l,r,m⟩
    · obtain ⟨f,h,b,l,r,m⟩:=nativeHardAb47 (g:=g) (P:=P) (Az:=Az) hq win.height hs (fun D=>∃s:KerD45Syzygy D, AbInput47 s)
        (fun z hz => by obtain ⟨d,s,t⟩:=al z hz; exact ⟨d,s,t,s,t⟩)
      exact ⟨(fun D=>∃s:KerD45Syzygy D, AbInput47 s), .inr ⟨fun _ x=>x,bud⟩,f,h,b,.inr l,r,m⟩
  obtain ⟨T,side,f,hard,wide,l,w,pp⟩:=start
  have s0:=side.imp And.left And.left
  choose d tag a b c m0 m1 m2 msg high using pp
  have route (z:K) (h:z∈S) : Route47 (d z h).D := by
    rcases s0 with a|b
    · obtain ⟨s,t⟩:=a _ (tag z h)
      exact ⟨s,.inl t⟩
    · obtain ⟨s,t⟩:=b _ (tag z h)
      exact ⟨s,.inr t⟩
  refine ⟨f,hard,wide,l,w,⟨d,route,s0.imp (fun t z h=>t _ (tag z h)) (fun t z h=>t _ (tag z h)),
    fun z h=>N47.chart47 (d z h) (clean z h),?_,?_,
    a,b,c,m0,m1,m2,msg,high⟩,?_⟩
  · intro z hz
    obtain ⟨s,t|l⟩:=route z hz
    · exact Sphere47.Area.g47 t.1 t.2
    · exact Sphere47.Area.ab47 l
  · intro z hz i
    rw [(d z hz).orders]
    exact BinaryOrderCap.order_le_three (by decide) _ _ g.fc g.F g.eq g.irreducible g.slope g.degree (g.ord i)

  · exact side.imp (fun h => ⟨fun z hz=>h.1 _ (tag z hz),h.2⟩) (fun h => ⟨fun z hz=>h.1 _ (tag z hz),h.2⟩)

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
