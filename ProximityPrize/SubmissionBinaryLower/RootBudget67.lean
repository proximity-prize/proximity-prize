import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
set_option Elab.async false

set_option linter.all false

section UnitQSquare60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47
open Polynomial B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1550000
local notation "K" => BinaryIRSProfile.Field
attribute [local irreducible] Ndom
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
namespace Span47
variable (s:f.Span47)
theorem pay60 (z:K) (D:K[X]) (du:∀i,s.D∣D*(f.H*s.U i)):
 s.D∣D*f.H^2*s.wz z:=by
 have w (i:Fin 2):s.D∣D*f.H^2*s.W i:=by
  obtain ⟨u,ue⟩:=du i
  rw[s.ui] at ue
  refine ⟨u*s.u i+D*f.H^2*s.v i-D*f.H*(f.recv i)^2*s.u i,?_⟩
  rw[W]
  linear_combination s.u i*ue
 unfold wz part
 rw[mul_add,mul_left_comm _ (zc47 q z^2)]
 exact dvd_add (w 0) (dvd_mul_of_dvd_right (w 1) _)
theorem cut60 {H l G e B m d:K[X]} (sq:Squarefree H) (hl:H*l=Ndom)
 (h:d∣B*m^4*H^2) (g:d∣G^4*m^4):
 d∣B*m^4*(G^4+Ndom*e^4)^2:=by
 let c:=gcd H (G^4)
 have hc:c∣H:=gcd_dvd_left _ _
 have cs:=Squarefree.squarefree_of_dvd hc sq
 have cg:c∣G:=(cs.dvd_pow_iff_dvd (by decide:4≠0)).mp (gcd_dvd_right _ _)
 have cy:c∣G^4+Ndom*e^4:=
  dvd_add (cg.trans (dvd_pow_self _ (by decide:4≠0)))
   (dvd_mul_of_dvd_left (hc.trans ⟨l,hl.symm⟩) _)
 have g':d∣B*m^4*G^4:=g.trans ⟨B,by ring⟩
 have b:d∣B*m^4*gcd (H^2) (G^4):=(dvd_gcd h g').trans (gcd_mul_left' _ _ _).dvd
 exact b.trans (mul_dvd_mul_left _
   (gcd_pow_left_dvd_pow_gcd.trans (pow_dvd_pow_of_dvd cy 2)))
end Span47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47.Family47
end UnitQSquare60

section UnitRootBudget67
namespace ProximityPrize.SubmissionBinaryLower.RootBudget67
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable {F : Type*} [Field F]
private theorem ord_pow (x:F) {p:F[X]} (hp:p≠0) (n:ℕ) :
    rootMultiplicity x (p^n)=n*rootMultiplicity x p:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp),ih,Nat.succ_mul]

private theorem ord_mul (x:F) {p q:F[X]} (hp:p≠0) (hq:q≠0) :
    rootMultiplicity x (p*q)=rootMultiplicity x p+rootMultiplicity x q:=
 rootMultiplicity_mul (mul_ne_zero hp hq)

private theorem row_products {T H D u v a b W:F[X]}
 (wu:W=H*u^2+T^2*v)
 (loc:T^2∣a*v+b*u)
 (line:T^2∣D*H^3*u) :
 T^2∣D*H^2*W ∧ T^4∣D^2*H^6*a*W:=by
 have cut:T^2∣D*H^3*a*v:=by
  have hh:=dvd_mul_of_dvd_right loc (D*H^3)
  have hv:=dvd_mul_of_dvd_left line b
  convert dvd_sub hh hv using 1
  ring
 constructor
 ·rw[wu,mul_add]
  apply dvd_add
  ·convert dvd_mul_of_dvd_left line u using 1
   ring
  ·exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 ·rw[wu,mul_add]
  apply dvd_add
  ·have h:=dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd line 2) (a*H)
   rw[←pow_mul] at h
   convert h using 1 <;> ring
  ·have h:=dvd_mul_of_dvd_left (mul_dvd_mul (dvd_refl (T^2)) cut) (D*H^3)
   rw[←pow_add] at h
   convert h using 1 <;> ring

/- Equality of the two orders at a simple root of H forces the v term
   to have a nonzero leading coefficient. The local equation then pays
   twice the order of m from a. -/
private theorem simple_row (x:F) {T H u v a b W:F[X]} (tn:T≠0) (hn:H≠0) (wn:W≠0)
 (an:a≠0) (wu:W=H*u^2+T^2*v) (loc:T^2∣a*v+b*u)
 (h:rootMultiplicity x H=1) (n:ℕ)
 (ht:rootMultiplicity x T=2*n) (hw:rootMultiplicity x W≤4*n) :
 2*n≤rootMultiplicity x a ∨ rootMultiplicity x W<4*n:=by
 by_cases low:rootMultiplicity x W<4*n
 ·exact Or.inr low
 left
 have tq:(Polynomial.X-Polynomial.C x)^(4*n)∣T^2:=by
  apply (le_rootMultiplicity_iff (pow_ne_zero 2 tn)).mp
  rw[ord_pow x tn,ht];omega
 have q:(Polynomial.X-Polynomial.C x)^(4*n)∣H*u^2:=by
  have k:(Polynomial.X-Polynomial.C x)^(4*n)∣W:=(le_rootMultiplicity_iff wn).mp (by omega)
  rw[wu] at k
  exact (dvd_add_left (dvd_mul_of_dvd_left tq v)).mp k
 have up:(Polynomial.X-Polynomial.C x)^(2*n)∣u:=by
  by_cases un:u=0
  ·simp[un]
  have z:=(le_rootMultiplicity_iff (mul_ne_zero hn (pow_ne_zero 2 un))).mpr q
  rw[ord_mul x hn (pow_ne_zero 2 un),h,ord_pow x un] at z
  exact (le_rootMultiplicity_iff un).mp (by omega)
 have vx:¬ (Polynomial.X-Polynomial.C x)∣v:=by
  intro d
  have hd:(Polynomial.X-Polynomial.C x)^(4*n+1)∣W:=by
   rw[wu,pow_succ]
   apply dvd_add
   ·have hu:=pow_dvd_pow_of_dvd up 2
    rw[←pow_mul,show 2*n*2=4*n by omega] at hu
    have hd:(Polynomial.X-Polynomial.C x)∣H:=by
     simpa only[pow_one] using (le_rootMultiplicity_iff hn (a:=x) (n:=1)).mp h.ge
    rw[mul_comm H]
    exact mul_dvd_mul hu hd
   ·exact mul_dvd_mul tq d
  have:=(le_rootMultiplicity_iff wn).mpr hd
  omega
 have av:(Polynomial.X-Polynomial.C x)^(2*n)∣a*v:=by
  have div:=(pow_dvd_pow (Polynomial.X-Polynomial.C x) (show 2*n≤4*n by omega)).trans (tq.trans loc)
  exact (dvd_add_left (dvd_mul_of_dvd_right up b)).mp div
 by_cases vz:v=0
 ·exact False.elim (vx (by rw[vz];exact dvd_zero _))
 have low:=(le_rootMultiplicity_iff (mul_ne_zero an vz)).mpr av
 rw[ord_mul x an vz] at low
 have h0:¬1≤rootMultiplicity x v:=by
  intro h1
  exact vx (by simpa only[pow_one] using (le_rootMultiplicity_iff vz).mp h1)
 omega

private theorem local_count (x:F) {T H D u v a b W M y0 G l e N B:F[X]}
 (tn:T≠0) (hn:H≠0) (dn:D≠0) (an:a≠0) (wn:W≠0)
 (mn:M≠0) (yn:y0≠0) (gn:G≠0) (ln:l≠0)
 (wu:W=H*u^2+T^2*v) (loc:T^2∣a*v+b*u) (line:T^2∣D*H^3*u)
 (eq:l*W=y0*M^4) (nd:H*l=N) (ye:y0=G^4+N*e^4) (gd:T∣(G*M)^2)
 (low:rootMultiplicity x H+rootMultiplicity x l≤1)
 (aa:rootMultiplicity x a≤rootMultiplicity x B+1):
 4*rootMultiplicity x T≤2*rootMultiplicity x D+6*rootMultiplicity x M+
    2*rootMultiplicity x B+8*rootMultiplicity x y0:=by
 have eq0:=congrArg (rootMultiplicity x) eq
 rw[ord_mul x ln wn,ord_mul x yn (pow_ne_zero 4 mn),ord_pow x mn] at eq0
 obtain ⟨large,full⟩:=row_products wu loc line
 have bd:=rootMultiplicity_le_rootMultiplicity_of_dvd
   (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 hn)) an) wn) full x
 rw[ord_pow x tn,ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 hn)) an) wn,
    ord_mul x (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 hn)) an,
    ord_mul x (pow_ne_zero 2 dn) (pow_ne_zero 6 hn),ord_pow x dn,ord_pow x hn] at bd
 by_cases hit:rootMultiplicity x y0=0
 ·by_cases ht:rootMultiplicity x H=0
  ·have f0:=rootMultiplicity_le_rootMultiplicity_of_dvd
     (mul_ne_zero (mul_ne_zero dn (pow_ne_zero 2 hn)) wn) large x
   rw[ord_pow x tn,ord_mul x (mul_ne_zero dn (pow_ne_zero 2 hn)) wn,
     ord_mul x dn (pow_ne_zero 2 hn),ord_pow x hn] at f0
   omega
  have hh:rootMultiplicity x H=1:=by omega
  have zero:rootMultiplicity x G=0:=by
   by_contra gp
   have hx:(Polynomial.X-Polynomial.C x)∣H:=by
    simpa only[pow_one] using (le_rootMultiplicity_iff hn (a:=x) (n:=1)).mp hh.ge
   have gx:(Polynomial.X-Polynomial.C x)∣G:=by
    simpa only[pow_one] using (le_rootMultiplicity_iff gn (a:=x) (n:=1)).mp (by omega)
   have dy:(Polynomial.X-Polynomial.C x)^1∣y0:=by
    rw[pow_one,ye,←nd]
    exact dvd_add (gx.trans (dvd_pow_self _ (by decide:4≠0)))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx _) _)
   have:=(le_rootMultiplicity_iff yn).mpr dy
   omega
  have tg:=rootMultiplicity_le_rootMultiplicity_of_dvd (pow_ne_zero 2 (mul_ne_zero gn mn)) gd x
  rw[ord_pow x (mul_ne_zero gn mn),ord_mul x gn mn,zero] at tg
  by_cases big:4≤rootMultiplicity x M
  ·omega
  by_cases top:rootMultiplicity x T=2*rootMultiplicity x M
  ·have adv:=simple_row x tn hn wn an wu loc hh _ top (by omega)
   omega
  omega
 omega

private theorem mapped_count (x:F) {T H D u v a b W M y0 G l e N B:F[X]}
 (tn:T≠0) (hn:H≠0) (dn:D≠0) (an:a≠0) (wn:W≠0)
 (mn:M≠0) (yn:y0≠0) (gn:G≠0) (ln:l≠0) (bn:B≠0)
 (wu:W=H*u^2+T^2*v) (loc:T^2∣a*v+b*u) (line:T^2∣D*H^3*u)
 (eq:l*W=y0*M^4) (nd:H*l=N) (ye:y0=G^4+N*e^4) (gd:T∣(G*M)^2)
 (unit:IsUnit N.derivative) (comb:∃ R S:F[X],B=a*R+a.derivative*S):
 rootMultiplicity x (T^4)≤rootMultiplicity x (D^2*M^6*B^2*y0^8):=by
 have low:rootMultiplicity x H+rootMultiplicity x l≤1:=by
  rw[←ord_mul x hn ln,nd]
  by_contra ng
  have nn:N≠0:=by rw[←nd];exact mul_ne_zero hn ln
  have h:(Polynomial.X-Polynomial.C x)^2∣N:=(le_rootMultiplicity_iff nn).mp (by omega)
  have dp:(Polynomial.X-Polynomial.C x)∣N.derivative:=by
   simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
  exact (prime_X_sub_C x).not_unit (isUnit_of_dvd_unit dp unit)
 have aa:rootMultiplicity x a≤rootMultiplicity x B+1:=by
  have pa:=pow_rootMultiplicity_dvd a x
  have pb:(Polynomial.X-Polynomial.C x)^(rootMultiplicity x a-1)∣B:=by
   obtain ⟨R,S,ab⟩:=comb
   rw[ab]
   exact dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans pa) _)
      (dvd_mul_of_dvd_left (pow_sub_one_dvd_derivative_of_pow_dvd pa) _)
  have:=(le_rootMultiplicity_iff bn).mpr pb
  omega
 have h0:=local_count x tn hn dn an wn mn yn gn ln wu loc line eq nd ye gd low aa
 rw[ord_pow x tn,ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 mn))
    (pow_ne_zero 2 bn)) (pow_ne_zero 8 yn),ord_mul x (mul_ne_zero (pow_ne_zero 2 dn)
    (pow_ne_zero 6 mn)) (pow_ne_zero 2 bn),ord_mul x (pow_ne_zero 2 dn) (pow_ne_zero 6 mn),
    ord_pow x dn,ord_pow x mn,ord_pow x bn,ord_pow x yn]
 exact h0

theorem degree {T H D u v a b W M y0 G l e N:F[X]}
 (tn:T≠0) (hn:H≠0) (dn:D≠0) (an:a≠0)
 (mn:M≠0) (yn:y0≠0) (gn:G≠0) (ln:l≠0)
 (wu:W=H*u^2+T^2*v) (loc:T^2∣a*v+b*u) (line:T^2∣D*H^3*u)
 (eq:l*W=y0*M^4) (nd:H*l=N) (ye:y0=G^4+N*e^4) (gd:T∣(G*M)^2)
 (unit:IsUnit N.derivative):
 4*T.natDegree≤2*D.natDegree+6*M.natDegree+
   2*(EuclideanDomain.gcd a a.derivative).natDegree+8*y0.natDegree:=by
 let B:=EuclideanDomain.gcd a a.derivative
 have bn:B≠0:=ne_zero_of_dvd_ne_zero an (EuclideanDomain.gcd_dvd_left _ _)
 have wn:W≠0:=by
  intro h
  rw[h,mul_zero] at eq
  exact mul_ne_zero yn (pow_ne_zero 4 mn) eq.symm
 let ι:=algebraMap F (AlgebraicClosure F)
 have d:T^4∣D^2*M^6*B^2*y0^8:=by
  apply (Polynomial.map_dvd_map' ι).mp
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (map_ne_zero (f:=ι) (pow_ne_zero 4 tn))
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots]
  simp only[Polynomial.map_mul,Polynomial.map_pow]
  apply mapped_count x (map_ne_zero (f:=ι) tn) (map_ne_zero (f:=ι) hn) (map_ne_zero (f:=ι) dn)
    (map_ne_zero (f:=ι) an) (map_ne_zero (f:=ι) wn) (map_ne_zero (f:=ι) mn) (map_ne_zero (f:=ι) yn)
    (map_ne_zero (f:=ι) gn) (map_ne_zero (f:=ι) ln) (map_ne_zero (f:=ι) bn)
    (u:=u.map ι) (v:=v.map ι) (b:=b.map ι) (N:=N.map ι) (e:=e.map ι)
  ·simp only[wu,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  ·simpa only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow] using
     (Polynomial.map_dvd_map' ι).mpr loc
  ·simpa only[Polynomial.map_mul,Polynomial.map_pow] using
     (Polynomial.map_dvd_map' ι).mpr line
  ·rw[←Polynomial.map_mul,eq,Polynomial.map_mul,Polynomial.map_pow]
  ·rw[←Polynomial.map_mul,nd]
  ·simp only[ye,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]
  ·simpa only[Polynomial.map_mul,Polynomial.map_pow] using
     (Polynomial.map_dvd_map' ι).mpr gd
  ·rw[derivative_map]
   exact unit.map (mapRingHom ι)
  ·refine ⟨(EuclideanDomain.gcdA a a.derivative).map ι,(EuclideanDomain.gcdB a a.derivative).map ι,?_⟩
   unfold B
   rw[EuclideanDomain.gcd_eq_gcd_ab,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,derivative_map]
 have bnd:=natDegree_le_of_dvd d (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn)
  (pow_ne_zero 6 mn)) (pow_ne_zero 2 bn)) (pow_ne_zero 8 yn))
 rw[natDegree_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 mn))
     (pow_ne_zero 2 bn)) (pow_ne_zero 8 yn),
    natDegree_mul (mul_ne_zero (pow_ne_zero 2 dn) (pow_ne_zero 6 mn)) (pow_ne_zero 2 bn),
    natDegree_mul (pow_ne_zero 2 dn) (pow_ne_zero 6 mn)] at bnd
 simpa only[natDegree_pow] using bnd
end
end ProximityPrize.SubmissionBinaryLower.RootBudget67
end UnitRootBudget67
