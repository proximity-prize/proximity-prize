import ProximityPrize.SubmissionBinaryLower.FourthNatSites48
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6407Prefix B6430Wall1R B6401QuotInterp N47 B6402HardFactor B6402MixedDegree B6407NativeLabelAssembly
open Family47 Projective47 Pole48
namespace Motion48
noncomputable section
set_option maxHeartbeats 850000
variable {S:Finset K} {q:ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}
open Family47.LinearJet.Pencil.Reduced.Equiv
theorem data_gcd {V:Finset K} (sz:6≤ V.card) (t:K[X]) (tm:t.Monic)
    (d:∀z∈V,NativeAt g z (P z) (Az z))
    (ch:∀z h,Charges (d z h).D t) (A:K[X]) (am:A.Monic) (ga:∀z h,GCD t ((d z h).D.gj 0) A)
    (tight:Bool) (duo:tight=true→∀z hz,loc (sites g t)∣t→loc (sites g t)∣(d z hz).D.gj 0 →
       Fixed.DuoIn50 t (loc (sites g t)) (d z hz).D.F):
    ∃p:B6430StrongFourthGates.Motion48.Data g (sites g t) V P t,
      p.E.natDegree=(sites g t).card∧p.D.natDegree+p.E.natDegree≤ t.natDegree∧p.tight=tight∧p.D.natDegree+p.E.natDegree=A.natDegree:=by
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< V.card by omega)
  obtain ⟨R,eq,rm,cop⟩:=et (d z hz) (ch z hz) (ga z hz) am V sz
  let E:=loc (sites g t)
  have em:E.Monic:=monic_prod_of_monic _ _ fun i _=>monic_X_sub_C _
  have ea:E∣A:=⟨R,eq.trans (mul_comm _ _)⟩
  have ra:R∣A:=⟨E,eq⟩
  have at₁:A∣t:=(ga z hz).1
  have ce (B:K[X]) (ba:B∣A) (y:K) (hy:y∈V):
      Mandatory.Center B (ca g.F) (cb g.F) g.F y (P y):=by
    obtain ⟨e0,e1⟩:=coords (d y hy)
    rw [←(d y hy).message]
    exact (ch y hy).center e0 e1 (d y hy).contact.symm (ba.trans at₁) (ba.trans (ga y hy).2.1)
  have deq:R.natDegree+E.natDegree=A.natDegree:=by
    rw [eq,natDegree_mul rm.ne_zero em.ne_zero]
  have bd:R.natDegree+E.natDegree≤ t.natDegree:=by
    have:=natDegree_le_of_dvd at₁ tm.ne_zero
    rwa [eq,natDegree_mul rm.ne_zero em.ne_zero] at this
  refine ⟨⟨R,E,ca g.F,cb g.F,rm,em,tm,ea.trans at₁,cop,coeff_cap g.F q 0,coeff_cap g.F q 1,
    ?_,ce R ra,ce E ea,?_,?_,fun i hi=>loc_factor i (sites g t) hi,?_,tight,?_,
    fun i hk hi=>free_sites (d z hz) (ch z hz) i hk hi V sz⟩,?_,?_,rfl,?_⟩
  · intro y hy
    rw [←(d y hy).contact]
    exact (ch y hy).shape
  · intro y hy
    let D:=(d y hy).D
    have gd:GCD t (D.f1.eval D.P) A:=(ga y hy).dual
      ((dvd_pow_self _ (by decide:2≠0)).trans ((ch y hy).germ D.P))
    rw [←(d y hy).message,←(d y hy).contact,←KerD45Data.f1]
    change ∃L:K[X],D.f1.eval D.P=R*E*L∧IsCoprime t L
    rw [show R*E=A from eq.symm]
    exact gd.split ((ch y hy).simple_h at₁ (ga y hy).2.1 _)
  · intro y hy
    rw [←(d y hy).message,←(d y hy).contact,←KerD45Data.f1]
    exact (d y hy).D.f1_eval_P_ne_zero
  · intro i hi y hy
    have h:=(at_sites (d y hy) (ch y hy) i hi V sz).1
    rw [←(d y hy).fitSet,(d y hy).fullFits] at h
    rw [←(d y hy).message,B6407HybridP64.eval_linePow]
    exact h.trans ((d y hy).received i)
  · intro tr y hy
    rw [←(d y hy).contact]
    exact duo tr y hy (ea.trans at₁) (ea.trans (ga y hy).2.1)
  · dsimp only
    exact loc_deg (sites g t)
  · dsimp only
    exact bd
  · dsimp only
    exact deq

theorem data {V:Finset K} (sz:6≤ V.card) (t:K[X]) (tm:t.Monic)
    (d:∀z∈V,NativeAt g z (P z) (Az z))
    (ch:∀z h,Charges (d z h).D t) (A:K[X]) (am:A.Monic) (ga:∀z h,GCD t ((d z h).D.gj 0) A)
    (tight:Bool) (duo:tight=true→∀z hz,loc (sites g t)∣t→loc (sites g t)∣(d z hz).D.gj 0 →
       Fixed.DuoIn50 t (loc (sites g t)) (d z hz).D.F):
    ∃p:B6430StrongFourthGates.Motion48.Data g (sites g t) V P t,
      p.E.natDegree=(sites g t).card∧p.D.natDegree+p.E.natDegree≤ t.natDegree∧p.tight=tight:=by
  obtain ⟨p,ed,dd,zt,_⟩:=data_gcd sz t tm d ch A am ga tight duo
  exact ⟨p,ed,dd,zt⟩

end
end Motion48

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
