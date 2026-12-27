import ProximityPrize.SubmissionBinaryLower.OuterStable72
import ProximityPrize.SubmissionBinaryLower.OuterSpots72
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.Outer72
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary B6407Table4Common
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
theorem bottom (d:NativeAt f z p a):d.D.gj 0=atSeed (cf f.F 1 0) z:=by
 have even:d.D.f1.coeff 0=d.D.gj 0:=by simpa using d.D.f1_coeff_even 0
 have eq:d.D.f1=(evalZContact f.F z).coeff 1:=by
  rw[←d.contact]
  unfold B6407Table4Common.KerD45Data.f1
  rfl
 rw[←even,eq]
 simp only[atSeed,cf,evalZContact,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
theorem spot_max (d:NativeAt f z p a) {h:K[X][X]}
  (ok:Clear BinaryIRSProfile.domain f.F h z)
  (ct:Caught BinaryIRSProfile.domain f.F h z):
  (spots d.D).card≤h.natDegree:=by
 let r:=(atSeed h z).map jK
 have inj:Function.Injective jK:=(algebraMap K L).injective
 have rn:r≠0:=(Polynomial.map_ne_zero_iff inj).mpr ok.hn
 have rd:r.natDegree=h.natDegree:=(natDegree_map_eq_of_injective inj _).trans ok.degree
 have sub:spots d.D⊆r.roots.toFinset:=by
  intro x hx
  obtain ⟨e,hx,hl,hb,hc⟩:=Finset.mem_filter.mp hx
  have ha:((d.D.gj 2).map jK).eval x=0:=((mem_roots
    (by intro z;rw[z,map_zero,eval_zero] at hl;exact hl rfl)).mp (Multiset.mem_toFinset.mp e))
  refine Multiset.mem_toFinset.mpr ((mem_roots rn).mpr ?_)
  let l:K[X]→+*L:=(evalRingHom x).comp (mapRingHom jK)
  have off:l (nodes BinaryIRSProfile.domain)≠0:=by
   unfold nodes;rw[map_prod]
   apply Finset.prod_ne_zero_iff.mpr
   intro i _
   change ((X-C (BinaryIRSProfile.domain i)).map jK).eval x≠0
   rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
   exact sub_ne_zero.mpr fun he=>hx ⟨i,he⟩
  have h2:d.D.gj 2=atSeed (cf f.F 1 4) z:=d.leading_specialization
  have h1:d.D.gj 1=atSeed (cf f.F 1 2) z:=d.middle_specialization
  rw[h2] at ha hl
  rw[h1] at hb
  rw[bottom d] at hc
  apply ct l off _ ha hb hc
  rw[←(shape f.slope f.invariant).1]
  unfold atSeed at hl ⊢
  rw[derivative_map,derivative_map] at hl
  exact hl
 exact (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans rd.le))
def Ready (f:Model u₀ u₁ q) (S:Finset K):Prop:=
 ∃ h:K[X][X],Gate f.F h (mixed q f.F) ∧ h.natDegree≤418626 ∧
   ∀z∈S,Clear BinaryIRSProfile.domain f.F h z ∧ Caught BinaryIRSProfile.domain f.F h z
theorem ready (f:Model u₀ u₁ q) (fw:f.WF≤5661500) (ht:mixed q f.F≤42*q):
 ∃ E:Finset K,E.card≤470000000*q∧∀ S:Finset K,(∀z∈S,z∉E)→Ready f S:=by
 obtain ⟨h,E,g,d,ec,t⟩:=stable BinaryIRSProfile.domain BinaryIRSProfile.card_index f.irreducible.ne_zero f.slope f.invariant f.quartic
  (f.fw.le.trans fw) ht
 exact ⟨E,ec,fun S hz=>⟨h,g,d,fun z e=>t z (hz z e)⟩⟩
end ProximityPrize.SubmissionBinaryLower.Outer72
