import ProximityPrize.SubmissionBinaryLower.FourthPolePrize48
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
open B6402MissedFibres B6402LocatorDivision BCHKSSubstitutionVanish Tangent47
variable {ι:Type} [Fintype ι] [DecidableEq ι]
variable {F:ContactPoly (Polynomial K)} {x:ι↪K} {y:ι→ K[X]} {k:ι→ℕ} {U:Finset ι}
    {S:Finset K} {P:K→ K[X]} {t:K[X]} {H:ℕ}
namespace FixedData
variable (p:FixedData F x y k U S P t H)

theorem samples {A:Finset K} {n:ℕ} (size:n≤ A.card):
    ∃z:Fin n ↪ K,∀i,z i∈A:=by
  let f:Fin n ↪ A:=(Fin.castLEEmb (show n≤ Fintype.card A by simpa using size)).trans
    (Fintype.equivFin A).symm.toEmbedding
  exact ⟨⟨fun i=>(f i).val,fun _ _ h=>f.injective (Subtype.ext h)⟩,fun i=>(f i).property⟩

set_option maxHeartbeats 1300000 in
theorem gate [Fintype K] (s J top d b q:ℕ)
    (lf:F.natDegree≤1) (df:contactDeriv F=0)
    (hy:∀i,(y i).natDegree≤ q) (hf:mixed q F≤ H)
    (room:top+H< Fintype.card K) (tr:t.natDegree< Fintype.card K)
    (size:top+(J+4*s)*H< S.card) (qh:q≤ H) (sj:s≤ J) (even:s%2=0):
    ∃T:Tri K →ₗ[K] (p.Charge s J top d b→ K),
      ∀G:ContactPoly (Polynomial K),G.natDegree≤ s→ contactDeriv G=0→totalDegree G≤ J →
      ∀Q:Tri K,Q=F.resultant G 1 s→Q≠0→Q.natDegree≤ J+4*s →
      (∀k i,((Q.coeff k).coeff i).natDegree≤ top)→WtLE 0 q 1 top Q →
      T Q=0→FixedPrize F G x y k U S P t s d b:=by
  obtain ⟨z,zs⟩:=samples size
  obtain ⟨w,ws⟩:=samples (show top+1≤ S.card by omega)
  obtain ⟨Tf,lfixed⟩:=Fixed.gateDuo t p.E p.it p.tight F s J top p.tm tr w (fun i=>p.shape _ (ws i)) (fun e i=>p.strong e _ (ws i))
  obtain ⟨Td,ld⟩:=Mandatory.gate p.D F p.A p.B (s/2) (J+4*s) top H p.dm p.ac p.bc z
    (fun i=>⟨_,p.dc _ (zs i)⟩)
  obtain ⟨Te,le⟩:=Mandatory.gate p.E F p.A p.B (s/2+b) (J+4*s) top H p.em p.ac p.bc z
    (fun i=>⟨_,p.ec _ (zs i)⟩)
  let Tk:Tri K →ₗ[K] (({i // k i=0} × Tangent47.Box d (top+2*d*H))→K):=
    LinearMap.pi (fun r=>(LinearMap.proj r.2).comp (Tangent.equations F (x r.1.val) (y r.1.val) d _))
  obtain ⟨cut,clear⟩:=divider (t^(4*s)) (pow_ne_zero _ p.tm.ne_zero)
  refine ⟨stack Tf ((stack Td (stack Te Tk)).comp cut),?_⟩
  intro G gs dg td Q eq qn qd zd wt test
  obtain ⟨tf,tests⟩:=stack_zero _ _ _ test
  obtain ⟨td0,tests⟩:=stack_zero Td (stack Te Tk) (cut Q) tests
  obtain ⟨te,tk⟩:=stack_zero Te Tk (cut Q) tests
  have E:=clear Q (lfixed G sj even lf gs df dg td Q eq qd zd tf)
  have fl:=reduced_flow F G s lf gs df dg even t p.tm.ne_zero (cut Q) (eq.symm.trans E)
  have zz:=quotient_seed Q _ (cut Q) qn E _ zd
  have ss:=(fun i=>shift_cap Q (cut Q) _ (x i) (y i) (hy i) wt qn E)
  have qq:(cut Q).natDegree≤ J+4*s:=(natDegree_le_of_dvd ⟨_,E.trans (mul_comm _ _)⟩ qn).trans qd
  apply p.prize s (J+4*s) top d b q G (cut Q) lf df gs hy hf (eq.symm.trans E) zz ss qq
    room fl z zs qh
  · intro l hl
    have:=ld _ lf df fl qq zz td0 l _ (p.dc l hl)
    rwa [show 2*(s/2)=s by omega] at this
  · intro l hl
    have:=le _ lf df fl qq zz te l _ (p.ec l hl)
    rwa [show 2*(s/2+b)=s+2*b by omega] at this
  intro i hi
  apply Tangent.sufficient F _ _ _ d top q H (hy i) hf (ss i)
  exact funext fun r=>congrFun tk (⟨i,hi⟩,r)
end FixedData

end
end ProximityPrize.SubmissionBinaryLower.Pole48
