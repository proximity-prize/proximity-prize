import ProximityPrize.SubmissionBinaryLower.TailBridge47
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY Ndom)
open B6401ContactKerD B6401QuotInterp B6402HardFactor B6402MixedDegree
open B6401FactorBound (G_val)
section
open B6407Table4Common B6407NativePlace B6407ScaledShearPullback B6407SmallGateOrdinary
open B6407GradedShear B6407HomogeneousShear
open B6407MixedTotal (three regular)
open B6407GateOrdinary (count same_counts)
open B6407H16Total (exceptionalCount)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
open B6407NativePlace.Fourth47 B6407ExteriorNative B6407Table4Common.KerD45Syzygy B6401KerDOrders
theorem tags_tight47 {u₀ u₁:I→ K} {q:ℕ} {f:B6402HardFactor.Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
  (cap: ∀ i,d.D.k i≤3):
  (tags47 d.D).card≤ exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ B6407LabelAlphabet.exceptions f ∪ B6407LabelAlphabet.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((slope_fibre_zero_iff_of_positive (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,native_middle_root_of_high_site (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[←d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (B6407LabelFibre.exceptional f)
 have e:B.filter (B6407LabelFibre.exceptional f)=B6407LabelAlphabet.exceptions f:=by
  unfold B B6407LabelAlphabet.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ B6407LabelFibre.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card≤(B6407LabelAlphabet.exceptions f).card+count f.k 3 at this
 omega
def AbProto48 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃f:Twin s,¬ CrossObjective6430 D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1310*(2*D.n0+D.n1)≤312014000+1197*D.n3∧D.gj 1≠0 ∧
 1000*cost D+1289*(2*D.n0+D.n1)≤311143000+1210*D.n3
theorem payment_of_tail47 (hq:q=1∨q=2) (window:ResidualWindow f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤506020)
  (tight42:1000*(f.WF-5242874)+1317*(count f.k 0+count f.k 1)≤314300000+1145*count f.k 3)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<73501)
  (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree)
  (s:KerD45Syzygy d.D) (ab:AbProto48 s):
  FamilyPayment u₀ u₁ q S P Az (coreBudget6430 q)∨AbInput47 s:=by
 have ev:=window_charge6430 window
 have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
 have counts:=same_counts d cap
 have w:=(factor_shear_of_reduction f.F q wY f.slope f.invariant (f.degree 0) f.quartic den red).2.1
 rw[f.fw] at w
 change den.natDegree+4*1048575+(1048575-1)≤ f.WF at w
 have upper:=window.weightCap
 have threeCount:(three f).card=count f.k 3:=rfl
 obtain ⟨t,ng,up,sh,mid,short41b⟩:=ab
 have tight:=tags_tight47 d low.orderCap
 have wu:=up
 rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2] at wu
 norm_num[wY] at wu
 have wl:=window.lower
 by_cases sm:abTail48 d.D
 ·by_cases ip:9589*(f.WF-5242874)+12849*(count f.k 0+count f.k 1)+1114*(exceptionalCount f+count f.k 3)≤3119140000+10611*count f.k 3
  case neg=>exact Or.inl (twinPayment64 hq window plane tight42 native gap cap (by omega) ip)
  have hs:9589*cost d.D+12849*(d.D.n0+d.D.n1)+1114*(tags47 d.D).card≤3119140000+10611*d.D.n3:=by
   rw[cost,d.weight,counts.1,counts.2.1,counts.2.2.2]
   norm_num[wY]
   omega
  have unpaid:=sm.2
  have wl':5242874≤d.D.W_F:=by rw[d.weight];exact wl
  have unpaid' : 1000000*(cost d.D:ℤ)+1208279*((d.D.n0:ℤ)+d.D.n1)-1107703*d.D.n3-
      74453*((denominator (d.D.gj 2)).natDegree:ℤ)+33295*(((tags47 d.D).card:ℤ)-d.D.n3)<288668000000:=by
   have ct:cost d.D=d.D.W_F-5242874:=by
    unfold cost
    rw[show 5*wY=5242875 by decide]
    omega
   rw[ct,Nat.cast_sub wl']
   push_cast
   clear * - unpaid
   omega
  exact Or.inr ⟨t,t.deriv_zero hs unpaid',ng,up,sh,mid,sm⟩
 left
 have sm:=(not_and.mp sm) short41b
 rw[d.weight,counts.1,counts.2.1,counts.2.2.2,stable] at sm
 have row:288668*1000000≤1000000*((f.WF:ℤ)-5242874)+2416768*(count f.k 0:ℤ)+1208279*(count f.k 1:ℤ)
   -1107703*(count f.k 3:ℤ)-74453*(den.natDegree:ℤ)+33295*(exceptionalCount f:ℤ):=by omega
 rcases freshSplit64 hq window plane tight42 native gap cap den red with paid|saved
 ·exact paid
 have pass:=B6447Tail.cross_pass q hq _ _ _ _ (exceptionalCount f) _ (Int.natCast_nonneg _)
   (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
   (by omega) (by omega) (by omega) (by omega) (by omega) saved row
 obtain ⟨E',n,parts,bill,sub,cov,tickets,tot⟩:=
  B6447Tail.payment_of_affine_H41 hq f window cap upper (by omega) den red S P Az native gap pass
 refine ⟨E',n,parts,bill,sub,cov,tickets,tot.trans ?_⟩
 unfold coreBudget6430 escapeReserve denominatorReserve
 omega
