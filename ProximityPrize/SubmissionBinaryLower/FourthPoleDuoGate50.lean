import ProximityPrize.SubmissionBinaryLower.BlockFourthPoleDuoCount50
import ProximityPrize.SubmissionBinaryLower.BlockFourthPoleDuoCount50
import ProximityPrize.SubmissionBinaryLower.FourthPoleStrip48
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Pole48
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem
open P64Found P64LineOrder
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5200
local notation (priority := high) "X" => Polynomial.X
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open B6407MixedGradedShear B6402ExceptionalSystem B6407TotalDegree P64Caps.Weighted
namespace Fixed

def DuoRows50 (tight:Bool) (s J d l:ℕ):Type:=if tight then Price50 s J d l else Col50 s J d
instance (tight:Bool) (s J d l:ℕ):Fintype (DuoRows50 tight s J d l):=by
  cases tight <;> unfold DuoRows50 <;> simp only [Bool.false_eq_true,if_false,if_true] <;> infer_instance
abbrev DuoIn50 (t E:K[X]) (F:ContactPoly K):=
  ∃H,Duo50 t E (F.coeff 0) (F.coeff 1) H

theorem pointDuo [Fintype K] (t E:K[X]) (et:E∣t) (F:ContactPoly K) (s J:ℕ)
    (mon:Monic t) (room:t.natDegree< Fintype.card K) (shape:Shape t F) (p:DuoIn50 t E F):
    ∃T:BiPoly K →ₗ[K] (Price50 s J t.natDegree E.natDegree→ K), ∀G:ContactPoly K,
      s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
      (∀j,(G.coeff j).natDegree≤ J-j) →
      ∀Q:BiPoly K,Q=F.resultant G 1 s→Q.natDegree≤ J+4*s→T Q=0 →
      C (t^(4*s))∣Q:=by
  obtain ⟨e,de,cop⟩:=choose_shift _ _ mon.ne_zero room shape.pr
  refine ⟨equationsDuo e t E s J,?_⟩
  intro G sj even fd gd df dg td Q eq cap zero
  have fx:dXBi (F.coeff 0)=0:=by
    simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 0) df
  obtain ⟨H,hs⟩:=p
  exact testDuo e t E et s J mon de _ _ H Q (by rw [eq];exact even_flow F G s fd gd df dg even)
    fx (proj_coprime _ _ _ shape.high cop) cap
    (by rw [eq];exact Taper.res _ _ _ _ sj shape.th shape.tf td) even sj hs
      (fun n hn=>by rw [eq];exact hs.res hn sj td) zero
open Tangent47
theorem gateDuo [Fintype K] (t E:K[X]) (et:E∣t) (tight:Bool) (F:ContactPoly (Polynomial K)) (s J top:ℕ)
    (mon:Monic t) (room:t.natDegree< Fintype.card K)
    (z:Fin (top+1)↪K) (shape:∀i,Shape t (evalZContact F (z i)))
    (p:tight=true→∀i,DuoIn50 t E (evalZContact F (z i))):
    ∃T:BiPoly (Polynomial K) →ₗ[K] (Fin (top+1)×DuoRows50 tight s J t.natDegree E.natDegree→ K),
      ∀G:ContactPoly (Polynomial K),
      s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
      totalDegree G≤ J →
      ∀Q:BiPoly (Polynomial K),Q=F.resultant G 1 s →
      Q.natDegree≤ J+4*s→(∀k i,((Q.coeff k).coeff i).natDegree≤ top) →
      T Q=0→ C ((t^(4*s)).map C)∣Q:=by
  cases tight with
  | false=> exact gate t F s J top mon room z shape
  | true=>
    have plan:=fun i:Fin (top+1)=>pointDuo t E et (evalZContact F (z i)) s J mon room (shape i) (p rfl i)
    refine ⟨LinearMap.pi (fun i:Fin (top+1)×DuoRows50 true s J t.natDegree E.natDegree=>
      (LinearMap.proj i.2).comp ((plan i.1).choose.comp (specL (z i.1)))),?_⟩
    intro G sj even fd gd df dg td Q eq cap zm zero
    refine interpolate z Q _ (fun k i=>by rw [Fintype.card_fin];exact Nat.lt_succ_of_le (zm k i)) ?_
    intro i
    refine (plan i).choose_spec (evalZContact G (z i)) sj even
      (natDegree_map_le.trans fd) (natDegree_map_le.trans gd) (sd_d _ _ df) (sd_d _ _ dg)
      ?_ (specialize Q (z i)) (by rw [eq,spec_res]) (natDegree_map_le.trans cap) ?_
    · intro j
      rw [evalZContact,coeff_map,Polynomial.coe_mapRingHom]
      refine natDegree_map_le.trans ?_
      by_cases h:G.coeff j=0
      · simp [h]
      have:=totalCap_coeff (totalDegree_le.mp td) j h
      omega
    · ext v
      exact congrFun zero (i,v)

end Fixed
end
end ProximityPrize.SubmissionBinaryLower.Pole48
