import ProximityPrize.SubmissionBinaryLower.FourthRoofCross48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3500000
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

noncomputable section
namespace LinearJet.Pencil.Reduced
namespace Roof47

theorem enough48 (u:v.Equiv w) (a:Span47.Param47 S 84 f.a) {z:K} (hz:z∈S) :
    ∃ x∈u.V,∃ y∈u.V,z≠x ∧ z≠y ∧ x≠y ∧ (j.h z).natDegree≤(j.h x).natDegree ∧
       (j.h z).natDegree≤(j.h y).natDegree := by
  obtain ⟨F,fd,fe⟩:=a (f.a z).natDegree
  have n:(f.a z).coeff (f.a z).natDegree≠0:=leadingCoeff_ne_zero.mpr (f.an z hz)
  have fn:F≠0:=by
    intro e
    exact n ((fe z hz).trans (by rw [e,eval_zero]))
  have fc:F.roots.toFinset.card≤84:=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans fd)
  let L:=u.V \ F.roots.toFinset
  have low(x:K)(hx:x∈L):(j.h z).natDegree≤(j.h x).natDegree:=by
    obtain ⟨hv,hn⟩:=Finset.mem_sdiff.mp hx
    have mem:=(u.good x hv).mem
    have d:(f.a z).natDegree≤(f.a x).natDegree:=by
      by_contra! h
      apply hn
      rw [Multiset.mem_toFinset,mem_roots fn]
      exact (fe x mem).symm.trans (coeff_eq_zero_of_natDegree_lt h)
    rw [j.ea _ hz,j.ea _ mem,natDegree_mul (j.hn z hz) j.an,natDegree_mul (j.hn x mem) j.an] at d
    lia
  have l:u.V.card≤ L.card+84:=by
    have e:=Finset.card_sdiff_add_card_inter u.V F.roots.toFinset
    have c:=(Finset.card_le_card (Finset.inter_subset_right (s₁:=u.V) (s₂:=F.roots.toFinset))).trans fc
    unfold L
    lia
  have :=u.size
  have sz:2≤(L.erase z).card:=by
     by_cases h:z∈L
     · have := Finset.card_erase_add_one h
       lia
     rw [Finset.erase_eq_of_notMem h]
     lia
  obtain ⟨x,hx⟩:=Finset.card_pos.mp (by lia : 0<(L.erase z).card)
  have :=Finset.card_erase_add_one hx
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by lia : 0<((L.erase z).erase x).card)
  obtain ⟨yx,hy⟩:=Finset.mem_erase.mp hy
  obtain ⟨yz,ly⟩:=Finset.mem_erase.mp hy
  obtain ⟨xz,lx⟩:=Finset.mem_erase.mp hx
  exact ⟨x,(Finset.mem_sdiff.mp lx).1,y,(Finset.mem_sdiff.mp ly).1,xz.symm,yz.symm,yx.symm,low x lx,low y ly⟩

theorem ugap_degree48 (hq:q=1∨q=2) (vn:v.V≠0) {x y:K} (ne:x≠y) :
    v.u x y≠0 ∧ (v.u x y).natDegree=v.V.natDegree := by
  change gap (q:=q) x y*v.V≠0 ∧ (gap (q:=q) x y*v.V).natDegree=_
  exact ⟨mul_ne_zero (gapn hq ne) vn,by rw [natDegree_mul (gapn hq ne) vn,gapd,zero_add]⟩


end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
