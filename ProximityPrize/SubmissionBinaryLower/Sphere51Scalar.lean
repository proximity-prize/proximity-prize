import ProximityPrize.SubmissionBinaryLower.Sphere51Ledger
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthBundle47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthExpMiss47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407NativeLabelAssembly B6407NativePlace B6407NativePlace.Fourth47
open B6401QuotInterp B6402HardFactor B6407GradedShear
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

attribute [local irreducible] Ndom

theorem scalar_direct51
    (price:∀{D:KerD45Data} {s:KerD45Syzygy D},GTame47 s ∨ AbInput47 s →
      Graph47.Ledger.quote51 D (2*320) 342 1649999999980000 ∧
      Graph47.Ledger.rate D 1 0 0 0 0 320 342 0):
    ScalarLaw51:=by
  intro u g U P Az low same many live
  have cap:g.WF≤5616000:=by
    obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
    obtain ⟨d,s,_,t⟩:=live j hj
    have ar:Area d.D:=by
      rcases t with t|t
      · exact Area.g47 t.1 t.2
      exact Area.ab47 t
    have ht:=ar.cap
    unfold H at ht
    rw [d.weight] at ht
    omega
  obtain ⟨A,b,c⟩:=N47.clean47 g low cap
  obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
    by_contra! h
    have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
    omega
  obtain ⟨d,s,ds,side⟩:=live z hz
  obtain ⟨qt,rate⟩:=price side
  have ct:=N47.chart47 d (c z cz)
  have each (y:K) (hy:y∈U):
      (P y).natDegree≤1048575 ∧
      (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative ∧ d.D.f1.eval (P y)≠0) ∧
      1479141≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+320:=by
    obtain ⟨e,_,_⟩:=live y hy
    rw [←e.message]
    have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
    refine ⟨e.D.hPdeg,?_,?_⟩
    · have h0:d.D.f0=e.D.f0:=by
        unfold KerD45Data.f0
        rw [hh]
      have h1:d.D.f1=e.D.f1:=by
        unfold KerD45Data.f1
        rw [hh]
      rw [h0,h1]
      refine ⟨?_,e.D.f1_eval_P_ne_zero⟩
      have h:=Projective47.at_real47 e.D
      rw [mul_comm]
      exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
    · have sub:e.D.Az⊆fitsProjective47 d.D e.D.P 1 1:=by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
          rw [e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
      rw [Finset.sdiff_empty]
      have ha:1478821≤e.D.Az.card:=e.D.hAz_card
      have:=Finset.card_le_card sub
      omega
  let T:=U.image P
  choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
  let V:=T.image r
  have sub:V⊆U:=by
    intro y hy
    obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
    exact hr Q hQ
  have inj:Set.InjOn P V:=by
    intro x hx y hy e
    obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
    rw [he Q hQ,he R hR] at e
    exact congrArg r e
  have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
  have bnd:=layer51 ct ds V P inj (fun y h=>(each y (sub h)).1)
    (fun y h=>(each y (sub h)).2.1) 320 ∅ (by simp) (fun y h=>(each y (sub h)).2.2) _ _ qt rate
  exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))

theorem scalar51:ScalarLaw51:=by
  apply scalar_direct51
  intro D s t
  have ar:Area D:=by
    rcases t with t|t
    · exact Area.g47 t.1 t.2
    exact Area.ab47 t
  obtain ⟨_,p32,ht⟩:=ar.ok
  refine ⟨quote342 320 ar.exc (by clear * - ht;omega),?_⟩
  have hx:HeightSlack47 D 0=0:=by unfold HeightSlack47;omega
  unfold Graph47.Ledger.rate
  rw [hx]
  clear * - p32
  omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
