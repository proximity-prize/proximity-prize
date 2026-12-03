import ProximityPrize.SubmissionLower.Band2327_OrdRoutes0
import ProximityPrize.SubmissionLower.Band2327_OrdRoutes1
import ProximityPrize.SubmissionLower.Band2327_SpreadWide

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Koala6971.Band2327.OrdinaryClaim
open _root_.Lower6960 _root_.Research6969
open Far6969RescueGeometry (Model Family)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open K1 (K I)
open K1_14 (L)

theorem graph_above_twenty_one : Koala6971.Band2327.OrdinaryComplete.GraphClassifier := by
  intro h lo hi D Crt word parents live geo pass f proj large
  exact Koala6971.Band2327.Classification.graph_above_twenty_one Crt word lo hi parents live geo pass proj large

private theorem cat_near : Koala6971.Band2327.OrdinaryComplete.Catalogue 2326 2329 Research6970.Height2313.OrdinaryBooks.near 351 := by
  intro b a lo hi
  fin_cases b
  · exact Koala6971.Band2327.OrdRouteNear0.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNear1.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNear2.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNear3.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNear4.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNear5.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNear6.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNear7.allDegrees a lo hi

theorem count_near {u del} {M:Model u del} {Γ} (F:Family M Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (P:Prefix6969Early.Packet F Crt 237500000000000000 133994566145700 1810000000000 351 6143)
    (lo : 2326 ≤ M.overhead.toNat) (upper : M.overhead.toNat ≤ 2329)
    (noPole:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈Γ,MarkResidues D (M.label z) (F.scalar z)) : Γ.card≤274817704529640950 :=
  Koala6971.Band2327.OrdinaryComplete.count graph_above_twenty_one cat_near
    Koala6971.Band2327.OrdRouteExtra64.extra64_near (by decide +kernel) (by decide) F Crt P lo upper noPole res

private theorem cat_quad19 : Koala6971.Band2327.OrdinaryComplete.Catalogue 2326 2329 Koala6971.Band2327.Books.nearQuadratic19_2326 337 := by
  intro b a lo hi
  fin_cases b
  · exact Koala6971.Band2327.OrdRouteNearQuadratic190.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNearQuadratic191.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNearQuadratic192.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNearQuadratic193.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNearQuadratic194.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNearQuadratic195.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNearQuadratic196.allDegrees a lo hi
  · exact Koala6971.Band2327.OrdRouteNearQuadratic197.allDegrees a lo hi

theorem count_quad19 {u del} {M:Model u del} {Γ} (F:Family M Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (P:Prefix6969Early.Packet F Crt 237000000000000000 124946739776520 1816939939404 337 5060)
    (lo : 2326 ≤ M.overhead.toNat) (upper : M.overhead.toNat ≤ 2329)
    (noPole:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈Γ,MarkResidues D (M.label z) (F.scalar z)) : Γ.card≤274817704529640950 :=
  Koala6971.Band2327.OrdinaryComplete.count graph_above_twenty_one cat_quad19
    Koala6971.Band2327.OrdRouteExtra64.extra64_nearQuadratic19 (by decide +kernel) (by decide) F Crt P lo upper noPole res

end Koala6971.Band2327.OrdinaryClaim
