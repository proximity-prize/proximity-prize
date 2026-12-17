import ProximityPrize.SubmissionBinaryLower.BlockFourthPoleDuoCount50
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
theorem choose_shift [Fintype K] (t c:K[X]) (tn:t≠0) (room:t.natDegree< Fintype.card K)
    (pr:∀g:K[X],g∣t→ g∣c→ g∣c.derivative→IsUnit g):
    ∃e:K[X],e.derivative=1∧IsCoprime t (c+e*c.derivative):=by
  let f:=fun z:K=>c+(X+C z)*c.derivative
  let b:=fun z:K=>EuclideanDomain.gcd t (f z)
  have bt (z:K):b z∣t:=EuclideanDomain.gcd_dvd_left _ _
  have bf (z:K):b z∣f z:=EuclideanDomain.gcd_dvd_right _ _
  have nz (z:K):b z≠0:=ne_zero_of_dvd_ne_zero tn (bt z)
  have cmp (z y:K) (ne:z≠y):IsCoprime (b z) (b y):=by
    let d:=EuclideanDomain.gcd (b z) (b y)
    have l:d∣b z:=EuclideanDomain.gcd_dvd_left _ _
    have r:d∣b y:=EuclideanDomain.gcd_dvd_right _ _
    have eq:f z-f y=C (z-y)*c.derivative:=by unfold f;rw [map_sub];ring
    have div:=dvd_sub (l.trans (bf z)) (r.trans (bf y))
    rw [eq] at div
    have h:IsUnit (C (z-y)):=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map C
    have cp:IsCoprime d (C (z-y)):=by
      obtain ⟨b,hb⟩:=h.exists_left_inv
      exact ⟨0,b,by rw [zero_mul,zero_add,hb]⟩
    have dc:d∣c.derivative:=cp.dvd_of_dvd_mul_left div
    have d0:d∣c:=(dvd_add_left (dvd_mul_of_dvd_right dc (X+C z))).mp (l.trans (bf z))
    exact EuclideanDomain.gcd_isUnit_iff.mp (pr _ (l.trans (bt z)) d0 dc)
  have H: ∃z:K,IsCoprime t (f z):=by
    by_contra! h
    have pos (z:K):1≤(b z).natDegree:=by
      by_contra! d
      apply h z
      apply EuclideanDomain.gcd_isUnit_iff.mp
      apply isUnit_iff_degree_eq_zero.mpr
      change degree (b z)=0
      rw [degree_eq_natDegree (nz z),show (b z).natDegree=0 by omega]
      rfl
    have dv:(∏z:K,b z) ∣ t:=
      Finset.prod_dvd_of_coprime (fun z _ y _ h=>cmp z y h) (fun z _=>bt z)
    have cap:=natDegree_le_of_dvd dv tn
    rw [natDegree_prod _ _ (fun z _=>nz z)] at cap
    have count:=(Finset.sum_le_sum (s:=Finset.univ) (f:=fun _:K=>1)
      (g:=fun z=> (b z).natDegree) (fun z _=>pos z)).trans cap
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Nat.cast_id] at count
    exact room.not_ge count
  obtain ⟨z,hz⟩:=H
  exact ⟨X+C z,by simp,hz⟩

structure Shape (t:K[X]) (F:ContactPoly K):Prop where
  relief50: ∃H,Relief50 t (F.coeff 0) (F.coeff 1) H
  th:Taper t (F.coeff 1) 0
  tf:Taper t (F.coeff 0) 1
  high: ∀k:ℕ,k≠0→ t^2∣(F.coeff 1).coeff k
  pr: ∀g:K[X],g∣t→ g∣(F.coeff 1).coeff 0→ g∣((F.coeff 1).coeff 0).derivative→IsUnit g

theorem point [Fintype K] (t:K[X]) (F:ContactPoly K) (s J:ℕ)
    (mon:Monic t) (room:t.natDegree< Fintype.card K) (shape:Shape t F):
    ∃T:BiPoly K →ₗ[K] (Col50 s J t.natDegree→ K), ∀G:ContactPoly K,
      s≤ J→s%2=0→F.natDegree≤1→G.natDegree≤ s→ contactDeriv F=0→ contactDeriv G=0 →
      (∀j,(G.coeff j).natDegree≤ J-j) →
      ∀Q:BiPoly K,Q=F.resultant G 1 s→Q.natDegree≤ J+4*s→T Q=0 →
      C (t^(4*s))∣Q:=by
  obtain ⟨e,de,cop⟩:=choose_shift _ _ mon.ne_zero room shape.pr
  refine ⟨equations50 e t s J,?_⟩
  intro G sj even fd gd df dg td Q eq cap zero
  have fx:dXBi (F.coeff 0)=0:=by
    simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 0) df
  obtain ⟨H,hs⟩:=shape.relief50
  exact tests50 e t s J mon de _ _ H Q (by rw [eq];exact even_flow F G s fd gd df dg even)
    fx (proj_coprime _ _ _ shape.high cop) cap
    (by rw [eq];exact Taper.res _ _ _ _ sj shape.th shape.tf td) even sj hs
      (fun n hn=>by rw [eq];exact hs.res hn sj td) zero
end Fixed

end
end ProximityPrize.SubmissionBinaryLower.Pole48
