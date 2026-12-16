import ProximityPrize.SubmissionBinaryLower.FourthRoofExtra49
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

theorem enough49 (u:v.Equiv w) (a:Span47.Param47 S 84 f.a) {z:K} (hz:z∈S) :
    ∃L⊆u.V,7≤ L.card ∧ ∀x∈L,(j.h z).natDegree≤(j.h x).natDegree := by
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
  exact ⟨L,Finset.sdiff_subset,by lia,low⟩

theorem samples49 (u:v.Equiv w) (pin:Pin f w g P Az) (hq:q=1∨q=2)
    (pa:Span47.Param47 S 84 f.a)
    {z:K} (h0:z=u.z ∨ z∈u.V) (hz:p.Good z) :
    let T:=p.r z*v.t
    let R:=p.r₁*v.t
    ∃U:Finset K,7≤ U.card ∧ R.natDegree≤ T.natDegree ∧
      ∀x∈U,(class49 (w.M0 z) (w.M1 z) (w.M2 z) (f.a z) (f.H*f.b z) (f.c z)
          (C x*v.V) (T+C x*R)).natDegree ≤ 6*T.natDegree+g.WF := by
  let T:=p.r z*v.t
  let R:=p.r₁*v.t
  let a (x:K):=z^q+x^q
  have inj:Function.Injective a:=by
    intro x y he
    have e:x^q=y^q:=add_left_cancel he
    by_contra n
    exact gapn hq n (by unfold gap LinearJet.x;rw [e,CharTwo.add_self_eq_zero])
  have eq (x:K):T+C (a x)*R=p.r x*v.t:=by
    unfold T R a LinearJet.Pencil.r LinearJet.x
    rw [map_add]
    linear_combination C (z^q)*p.r₁*v.t*CharTwo.two_eq_zero (R:=K[X])
  have eq' (x:K):C (a x)*v.V=v.u z x:=by
    unfold a LinearJet.Pencil.Reduced.u LinearJet.x
    rw [map_add]
  have rs:(p.r z).natDegree=(p.r u.z).natDegree:= by
    rcases h0 with e|e
    · rw [e]
    exact (u.same _ e).symm
  have re (x:K)(hx:x∈u.V):(p.r z).natDegree=(p.r x).natDegree:=rs.trans (u.same _ hx)
  obtain ⟨L,sub,sz,hh⟩:=enough49 u pa hz.mem
  refine ⟨L.image a,by rw [Finset.card_image_of_injective _ inj];exact sz,?_,?_⟩
  · obtain ⟨x,hx,y,hy,zx,_⟩ := enough48 u pa hz.mem
    have an:C (a x)≠0:=by
      unfold a
      rw [map_add]
      exact gapn hq zx
    by_cases rn:R=0
    · change R.natDegree≤_
      rw [rn,natDegree_zero]
      exact Nat.zero_le _
    have c: C (a x)*R=p.r x*v.t-T:=by rw [←eq];ring
    have b:=(congrArg natDegree c).le.trans (natDegree_sub_le _ _)
    rw [natDegree_mul an rn,natDegree_C,zero_add,natDegree_mul (u.good x hx).rn v.tn,
        ←re x hx] at b
    change R.natDegree≤ T.natDegree
    unfold T at *
    rw [natDegree_mul hz.rn v.tn] at b ⊢
    simpa using b
  · intro l hl
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hl
    have xy:=sub hx
    have d:=mf_cap48 (pin.d x (u.good x xy).mem).D 0
    rw [←pin.m0 x (u.good x xy).mem] at d
    have md:=(show (w.M0 x).natDegree≤ g.WF by simpa only [Fin.val_zero,mul_zero,zero_mul,add_zero,(pin.d _ _).weight] using d)
    have cap:=crossing_cap48 u h0 xy hz (re _ xy) (hh x hx) _ md
    unfold LinearJet.Pencil.con at cap
    rw [form48 hz.mem,←re _ xy] at cap
    change (class49 _ _ _ _ _ _ _ (T+C (a x)*R)).natDegree≤6*T.natDegree+g.WF
    rw [eq,eq']
    unfold T
    rw [natDegree_mul hz.rn v.tn]
    exact cap

end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
