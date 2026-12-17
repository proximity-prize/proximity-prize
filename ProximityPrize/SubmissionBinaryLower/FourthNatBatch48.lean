import ProximityPrize.SubmissionBinaryLower.BlockFourthPoleDuoExpand50
import ProximityPrize.SubmissionBinaryLower.FourthNatData48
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
theorem batch_gcd (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g)
    {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t)
    (td:v.t.natDegree≤2000) (large:100001000000≤ V.card):
    ∃U⊆V,V.card≤ U.card+168000 ∧
      ∀W⊆U,6≤ W.card → ∃z:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) W P (normalize v.t),
      z.E.natDegree=(sites g (normalize v.t)).card∧z.D.natDegree+z.E.natDegree≤(normalize v.t).natDegree ∧
        (p.r₀.derivative=0→p.r₁.derivative=0→z.tight=true) ∧
        z.D.natDegree+z.E.natDegree≤(EuclideanDomain.gcd v.t ((x.d u.z u.hz.mem).D.gj 0)).natDegree:=by
  let t:=normalize v.t
  have tm:t.Monic:=monic_normalize v.tn
  have tn:t.natDegree≤2000:=by rwa [show t=normalize v.t from rfl,natDegree_normalize]
  have subS:V⊆S:=fun z h=>(u.good z (sub h)).mem
  obtain ⟨U,us,b,A,am,gc⟩:=cohort x hq win subS t tm.ne_zero (by omega)
  have enough : 84 < U.card := by omega
  have ah : A ∣ f.c u.z := by
    rw [(cp x hq win).interpolate (us.trans subS) enough u.z u.hz.mem]
    exact Finset.dvd_sum fun z hz => dvd_mul_of_dvd_right (gc z hz).2.1 _
  have atp : A ∣ v.t := by
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0 < U.card by omega)
    exact (gc z hz).1.trans (normalize_associated v.t).dvd
  rw [x.c u.z u.hz.mem] at ah
  have ag:=EuclideanDomain.dvd_gcd atp ah
  have adeg:=natDegree_le_of_dvd ag
    (ne_zero_of_dvd_ne_zero v.tn (EuclideanDomain.gcd_dvd_left _ _))
  refine ⟨U,us,by omega,?_⟩
  intro W ws sz
  let tight:=decide (p.r₀.derivative=0∧p.r₁.derivative=0)
  have gd (z:K) (hz:z∈W):GCD t ((x.d z (subS (us (ws hz)))).D.gj 0) A:=by
    rw [←x.c z (subS (us (ws hz)))]
    exact gc z (ws hz)
  have duo (tr:tight=true) (y:K) (hy:y∈W)
      (th:loc (sites g t)∣t) (ec:loc (sites g t)∣(x.d y (subS (us (ws hy)))).D.gj 0):
      Fixed.DuoIn50 t (loc (sites g t)) (x.d y (subS (us (ws hy)))).D.F:=by
    obtain ⟨d₀,d₁⟩:=of_decide_eq_true tr
    have dt:=(normalize_associated v.t).dvd
    have e:=th.trans dt
    have ht:=us (ws hy)
    obtain ⟨N,ln⟩:=u.duoJet50 x (sub ht) hq (rt y ht) sub rt (by omega) e ec d₀ d₁
    have c:=(charges u x hq (sub ht) (rt y ht)).simple
    have sp:∀a:L₀,zmap a v.t=0→zmap a ((x.d y (subS ht)).D.gj 0)=0 →
        zmap a ((x.d y (subS ht)).D.gj 0).derivative≠0:=by
      intro a ha
      exact c a (van_dvd ha (normalize_associated v.t).symm.dvd)
    obtain ⟨r⟩:=duo_reduce50 v.tn N ln e sp
    obtain ⟨H,jh⟩:=duo_expand50 r
    rw [KerD45Data.f0,KerD45Data.f1] at jh
    exact ⟨H,duo_down50 jh dt⟩
  obtain ⟨z,a,b,zt,sg⟩:=data_gcd sz t tm (fun y h=>x.d y (subS (us (ws h))))
    (fun z hz=>charges u x hq (sub (us (ws hz))) (rt z (us (ws hz)))) A am gd tight duo
  exact ⟨z,a,b,(fun h k=>zt.trans (decide_eq_true ⟨h,k⟩)),sg.le.trans adeg⟩
theorem batch (u:v.Equiv w) (x:Pin f w g P Az) (hq:q=1∨q=2) (win:ResidualWindow g)
    {V:Finset K} (sub:V⊆u.V) (rt:∀z∈V,IsCoprime (p.r z) v.t)
    (td:v.t.natDegree≤2000) (large:100001000000≤ V.card):
    ∃U⊆V,V.card≤ U.card+168000 ∧
      ∀W⊆U,6≤ W.card → ∃z:B6430StrongFourthGates.Motion48.Data g (sites g (normalize v.t)) W P (normalize v.t),
      z.E.natDegree=(sites g (normalize v.t)).card∧z.D.natDegree+z.E.natDegree≤(normalize v.t).natDegree ∧
        (p.r₀.derivative=0→p.r₁.derivative=0→z.tight=true):=by
  obtain ⟨U,us,card,good⟩:=batch_gcd u x hq win sub rt td large
  refine ⟨U,us,card,?_⟩
  intro W ws hs
  obtain ⟨z,ed,dd,zt,_⟩:=good W ws hs
  exact ⟨z,ed,dd,zt⟩
end
end Motion48
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
