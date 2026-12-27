import ProximityPrize.SubmissionBinaryLower.TAsymJet70
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1100000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial
open scoped BigOperators Classical
noncomputable section
namespace Common73
variable {F:Type} [Field F] [CharP F 2]

/-- Coefficients of the expansion at a variable base point. -/
def jet (p:F[X]) : F[X][X] := taylor Polynomial.X (p.map C)

theorem jet_coeff (p:F[X]) (i:ℕ) :
    (jet p).coeff i = hasseDeriv i p := by
 rw[jet,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]

theorem jet_zero (p:F[X]) : (jet p).coeff 0 = p := by
 rw[jet_coeff,hasseDeriv_zero];rfl

def line (l a:F[X]) : F[X][X] := l.map C * jet a

theorem line_eval {K:Type} [Field K] (ι:F →+* K) (x:K) (l a:F[X]) (i:ℕ) :
    (((line l a).coeff i).map ι).eval x =
      ((l.map ι) * taylor x (a.map ι)).coeff i := by
 let f : F[X] →+* K := eval₂RingHom ι x
 have cf:f.comp C=ι:=by ext y;simp[f]
 rw[eval_map]
 change f ((line l a).coeff i)=_
 rw[←coeff_map,line,jet,Polynomial.map_mul,map_taylor,Polynomial.map_map,
     Polynomial.map_map,cf,show f Polynomial.X=x by simp[f]]

private theorem line_ne {K:Type} [Field K] (ι:F →+* K) (x:K) (l a:F[X])
    (az:a≠0) (l0:l.coeff 0=0) (l1:l.coeff 1≠0) :
    ((line l a).coeff (1+rootMultiplicity x (a.map ι)) |>.map ι).eval x ≠ 0 := by
 have c1:(l.map ι).coeff 1≠0:=by rw[coeff_map];exact (map_ne_zero_iff ι ι.injective).mpr l1
 have ln:l.map ι≠0:=by intro h;rw[h,coeff_zero] at c1;contradiction
 have d:(l.map ι).natTrailingDegree=1:=by
  have p:=natTrailingDegree_le_of_ne_zero c1
  have q:=natTrailingDegree_ne_zero.mpr ⟨ln,by rw[coeff_map,l0,map_zero]⟩
  omega
 have tn:taylor x (a.map ι)≠0:=fun e=>Polynomial.map_ne_zero (f:=ι) az ((taylor_eq_zero _ _).mp e)
 rw[line_eval,rootMultiplicity_eq_natTrailingDegree,←taylor_apply,←d,←natTrailingDegree_mul ln tn]
 exact coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero ln tn)

theorem order_pow {K:Type} [Field K] (x:K) (p:K[X]) (hn:p≠0) (n:ℕ) :
    rootMultiplicity x (p^n)=n*rootMultiplicity x p:=by
 induction n with
 | zero=>simp
 | succ i ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i hn) hn),ih,Nat.succ_mul]

theorem deriv_floor {K:Type} [Field K] (x:K) (p:K[X]) (dn:p.derivative≠0) :
    rootMultiplicity x p ≤ rootMultiplicity x p.derivative + 1:=by
 generalize h:rootMultiplicity x p=n
 cases n with
 | zero=>omega
 | succ n=>
  have dv:(Polynomial.X-C x)^(n+1)∣p := h ▸ pow_rootMultiplicity_dvd p x
  obtain ⟨q,e⟩:=dv
  suffices n≤rootMultiplicity x p.derivative by omega
  apply (le_rootMultiplicity_iff dn).mpr
  rw[e,derivative_mul,derivative_pow,Nat.add_sub_cancel,pow_succ]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  ·exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- If the first six local coefficients are paid by W, only roots of
multiplicity at least six can cost an extra unit. -/
theorem charge (l a u:F[X]) (az:a≠0) (wn:u.derivative≠0) (dv:a∣u)
    (l0:l.coeff 0=0) (l1:l.coeff 1≠0)
    (sm:∀ i:ℕ, i≤6 → a∣u.derivative*(line l a).coeff i) :
    5*a.natDegree ≤ 6*u.derivative.natDegree:=by
 let K:=AlgebraicClosure F
 let ι:F →+* K:=algebraMap F K
 let A:=a.map ι
 let W:=u.derivative.map ι
 have an:A≠0:=Polynomial.map_ne_zero az
 have nw:W≠0:=Polynomial.map_ne_zero wn
 have un:u≠0:=by intro h;rw[h,map_zero] at wn;contradiction
 have cmp (x:K) : 5*rootMultiplicity x A ≤ 6*rootMultiplicity x W:=by
  by_cases smal:rootMultiplicity x A≤5
  ·let i:=1+rootMultiplicity x A
   let b:=((line l a).coeff i).map ι
   have be:b.eval x≠0:=line_ne ι x l a az l0 l1
   have bn:b≠0:=by intro z;rw[z,eval_zero] at be;contradiction
   have dd:A ∣ W*b:=by
    have h:=Polynomial.map_dvd ι (sm i (by unfold i;omega))
    rw[Polynomial.map_mul] at h;exact h
   have le:=rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero nw bn) dd x
   rw[rootMultiplicity_mul (mul_ne_zero nw bn),rootMultiplicity_eq_zero (show ¬b.IsRoot x from be)] at le
   omega
  have le:rootMultiplicity x A ≤ rootMultiplicity x (u.map ι):=
    rootMultiplicity_le_rootMultiplicity_of_dvd (Polynomial.map_ne_zero un) (Polynomial.map_dvd ι dv) x
  have bound:=deriv_floor x (u.map ι) (by rw[derivative_map];exact nw)
  rw[derivative_map] at bound
  change _ ≤ rootMultiplicity x W+1 at bound
  omega
 have div:A^5∣W^6:=by
  rw[(IsAlgClosed.splits _).dvd_iff_roots_le_roots (pow_ne_zero 5 an) (pow_ne_zero 6 nw),Multiset.le_iff_count]
  intro x
  rw[count_roots,count_roots,order_pow x A an,order_pow x W nw]
  exact cmp x
 have le:=natDegree_le_of_dvd div (pow_ne_zero 6 nw)
 unfold A W at le
 rwa[natDegree_pow,natDegree_pow,natDegree_map,natDegree_map] at le

theorem jet_mul (p q:F[X]) : jet (p*q)=jet p*jet q:=by
 rw[jet,Polynomial.map_mul,taylor_mul];rfl

theorem jet_add (p q:F[X]) : jet (p+q)=jet p+jet q:=by
 rw[jet,Polynomial.map_add,map_add];rfl

theorem jet_pow (p:F[X]) (n:ℕ) : jet (p^n)=(jet p)^n:=by
 rw[jet,Polynomial.map_pow,taylor_pow];rfl

theorem jet_lin {h:F[X]} (add:AddPoly h) : jet h=h.map C+C h:=by
 let φ:F →+* F[X][X] := C.comp C
 have hh:=add _ φ Polynomial.X (C Polynomial.X)
 have hx:h.eval₂ φ Polynomial.X = h.map C:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_C_X]
 have hy:h.eval₂ φ (C Polynomial.X)=C h:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_at_apply,eval_map,eval₂_C_X]
 rw[hx,hy,eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],eval_map] at hh
 exact hh

theorem coeff1 {R:Type} [CommRing R] (u v:R[X]) :
    (u*v).coeff 1=u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>u.coeff i*v.coeff j) 1]
 simp [Finset.sum_range_succ]

theorem lin_zero {h:F[X]} (add:AddPoly h) : h.coeff 0=0:=by
 have t:=congrArg (fun p:F[X][X]=>p.coeff 0) (jet_lin add)
 simp only[jet_zero,coeff_add,coeff_map,coeff_C_zero] at t
 exact C_injective (add_right_cancel (t.symm.trans (zero_add _).symm) |>.trans (map_zero C).symm)

def beam (J e B:F[X]) : F[X][X] := (C e*jet J-C J*jet e)*jet B

theorem beam_one (J e B:F[X]) :
    (beam J e B).coeff 1=(J*e).derivative*B:=by
 rw[beam,coeff1,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   jet_zero,jet_zero,jet_zero,jet_coeff J,jet_coeff e,hasseDeriv_one,derivative_mul]
 linear_combination -(J*e.derivative*B)*CharTwo.two_eq_zero (R:=F[X])

theorem line_one (l A:F[X]) (l0:l.coeff 0=0) :
    (line l A).coeff 1=C (l.coeff 1)*A:=by
 rw[line,coeff1,coeff_map,coeff_map,l0,map_zero,zero_mul,zero_add,jet_zero]

def Small (p:F[X][X]) (n:ℕ) : Prop := ∀ i, (p.coeff i).natDegree ≤ n

theorem Small.jetS (p:F[X]) : Small (jet p) p.natDegree:=by
 intro i
 rw[jet_coeff]
 exact (natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _)

theorem Small.row (p:F[X]) : Small (p.map C) 0:=by
 intro i;rw[coeff_map,natDegree_C]

theorem Small.fixed (p:F[X]) : Small (C p) p.natDegree:=by
 intro i;rw[coeff_C];split <;> simp

theorem Small.mul {p q:F[X][X]} {a b:ℕ} (h:Small p a) (k:Small q b) : Small (p*q) (a+b):=by
 intro i
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact natDegree_mul_le.trans (Nat.add_le_add (h _) (k _))

theorem Small.plus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
    (ha:a≤c) (hb:b≤c) : Small (p+q) c:=by
 intro i
 rw[coeff_add]
 exact (natDegree_add_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))

theorem Small.minus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
    (ha:a≤c) (hb:b≤c) : Small (p-q) c:=by
 intro i
 rw[coeff_sub]
 exact (natDegree_sub_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))

theorem beam_degree (J e B h p:F[X]) (eq:J=h*e+p) (add:AddPoly h) :
    Small (beam J e B) (e.natDegree+max e.natDegree p.natDegree+B.natDegree):=by
 have quot:C e*jet J-C J*jet e =
    (C e*h.map C*jet e + C e*jet p) - C p*jet e:=by
  rw[eq,jet_add,jet_mul,jet_lin add,map_add,map_mul];ring
 rw[beam,quot]
 apply Small.mul _ (Small.jetS B)
 apply Small.minus _ ((Small.fixed p).mul (Small.jetS e)) le_rfl (by omega)
 exact (((Small.fixed e).mul (Small.row h)).mul (Small.jetS e)).plus
  ((Small.fixed e).mul (Small.jetS p)) (by omega) (by omega)

theorem line_degree (l A:F[X]) : Small (line l A) A.natDegree:=by
 simpa [line] using (Small.row l).mul (Small.jetS A)

theorem jet_freeze (p:F[X]) :
    ∃ q:F[X][X], jet (p^32)=C (p^32)+Polynomial.X^32*q:=by
 have dv:Polynomial.X ∣ jet p - C p:=by rw[X_dvd_iff,coeff_sub,jet_zero,coeff_C_zero,sub_self]
 obtain ⟨q,eq⟩:=dv
 refine ⟨q^32,?_⟩
 rw[jet_pow,sub_eq_iff_eq_add.mp eq,show (32:ℕ)=2^5 by decide,
    add_pow_char_pow _ _ 2,mul_pow,map_pow,add_comm]

theorem jet_fiber (e p U l:F[X]) (uu:U=l*e^32+p^32) (add:AddPoly l) :
    ∃ q:F[X][X], jet U=C U+l.map C*C (e^32)+Polynomial.X^32*q:=by
 obtain ⟨a,ha⟩:=jet_freeze e
 obtain ⟨b,hb⟩:=jet_freeze p
 refine ⟨jet l*a+b,?_⟩
 rw[uu,jet_add,jet_mul,ha,hb,jet_lin add,map_add,map_mul];ring

theorem residue (e J U l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (i:ℕ) (hi:i<32) :
    G∣(beam J e B).coeff i - e^33*(line l A).coeff i:=by
 obtain ⟨q,eq⟩:=jet_fiber e p U l uu add
 have step:jet J*jet B=jet U*jet A:=by rw[gg,jj,jet_mul,jet_mul];ring
 let t:=C e*C B*jet A - C A*jet e*jet B
 have mod:beam J e B-C (e^33)*line l A =
     C G*t + Polynomial.X^32*(C e*q*jet A):=by
  unfold t beam line
  rw[sub_mul,mul_assoc (C e),step,eq,gg,jj,map_mul,map_mul,map_pow,map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) mod
 simp only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt hi),add_zero] at h
 exact ⟨_,h⟩

theorem small_cancel (G v w:F[X]) (gn:G≠0) (dv:G∣v-w)
    (le:v.natDegree<G.natDegree) (lt:w.natDegree<G.natDegree) : v=w:=by
 apply sub_eq_zero.mp
 by_contra h
 have ge:=natDegree_le_of_dvd dv h
 exact (not_le.mpr ((natDegree_sub_le _ _).trans_lt (max_lt le lt))) ge

theorem common (J e U h l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:AddPoly l) (eq:J=h*e+p) (high:AddPoly h)
    (gn:G≠0) (an:A≠0) (ab:IsCoprime A B) (wn:(J*e).derivative≠0) (l1:l.coeff 1≠0)
    (cost:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree) :
    5*A.natDegree ≤ 6*(J*e).derivative.natDegree:=by
 have l0:=lin_zero add
 refine charge l A (J*e) an wn (dvd_mul_of_dvd_left (by rw[jj];exact dvd_mul_left _ _) _) l0 l1 ?_
 intro i hi
 let R:=beam J e B
 let L:=line l A
 have res (k:ℕ) (hk:k<32) : G∣R.coeff k-e^33*L.coeff k:=residue e J U l p G A B jj gg uu add k hk
 have dv:G∣R.coeff i*L.coeff 1 - R.coeff 1*L.coeff i:=by
  have t:=dvd_sub (dvd_mul_of_dvd_left (res i (by omega)) (L.coeff 1))
    (dvd_mul_of_dvd_left (res 1 (by decide)) (L.coeff i))
  convert t using 1
  ring
 have top (k m:ℕ):(R.coeff k*L.coeff m).natDegree<G.natDegree:=
  natDegree_mul_le.trans_lt ((Nat.add_le_add (beam_degree J e B h p eq high k) (line_degree l A m)).trans_lt cost)
 have ex:=small_cancel _ _ _ gn dv (top i 1) (top 1 i)
 unfold L R at ex
 rw[line_one l A l0,beam_one] at ex
 apply ab.dvd_of_dvd_mul_left
 rw[←mul_assoc,mul_comm B,←ex]
 exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem split_common (J U:F[X]) (jn:J≠0) :
    ∃ G A B m n:F[X],G≠0 ∧ J=G*A ∧ U=G*B ∧ IsCoprime A B ∧ G=J*m+U*n:=by
 let G:=EuclideanDomain.gcd J U
 obtain ⟨A,ha⟩:=EuclideanDomain.gcd_dvd_left J U
 obtain ⟨B,hb⟩:=EuclideanDomain.gcd_dvd_right J U
 change J=G*A at ha
 change U=G*B at hb
 have gn:G≠0:=by intro z;rw[ha,z,zero_mul] at jn;contradiction
 let m:=EuclideanDomain.gcdA J U
 let n:=EuclideanDomain.gcdB J U
 have eq:G=J*m+U*n:=EuclideanDomain.gcd_eq_gcd_ab _ _
 refine ⟨G,A,B,m,n,gn,ha,hb,⟨m,n,?_⟩,eq⟩
 apply mul_left_cancel₀ gn
 rw[ha,hb] at eq
 linear_combination -eq

theorem degree73 {S:Source F} {h l p:F[X]} (f:Frame S 32 65536 h l p)
    (wn:(S.J*S.e).derivative≠0) (l1:l.coeff 1≠0)
    (hi:S.U.natDegree < 62700) : Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 obtain ⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=split_common S.J S.U f.jn
 have an:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have bn:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 refine ⟨1,by decide,G,gn,?_,?_⟩
 ·by_contra hp
  have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
  have cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
  have ch:=common S.J S.e S.U h l p G A B jj gg uu f.low f.ej f.high gn an ab wn l1 cost
  have wd:=beam_degree S.J S.e 1 h p f.ej f.high 1
  rw[beam_one,mul_one,natDegree_one,add_zero] at wd
  omega
 intro R _ _ σ x y nil hj hu _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[hj,hu,zero_mul,zero_mul,add_zero]

end Common73
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open B6444Field Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem prepareCommon73 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L)
  (lo hi:List BF64) (D0:ℕ) (hD:2^j*D0=524288)
  (ld:(linear emb lo).natDegree=2^(j+1))
  (split:Ndom=linear emb lo+(linear emb hi)^(2^(j+2))) :
  let U:=alphaY (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a ∧
   S.J=J ∧ S.e=e ∧
   S.U.natDegree=U.natDegree∧B.den.natDegree=2^j*S.e.natDegree ∧
   ∀ M:ℕ,Witness S M → Mass (A.secondG B) U sites≤(M:ℤ):=by
 intro U
 let a:=J+linear emb hi*e
 let g:=A.gamma^4
 let V:=C g*U
 let S:Source K:=⟨e,J,V,2^(j+2)⟩
 have ys:U.Separable:=alphaY_separable (c:=C A.eta) B.coprime
 have gn:g≠0:=pow_ne_zero _ A.gamma_ne
 have un:V≠0:=mul_ne_zero (C_ne_zero.mpr gn) ys.ne_zero
 have vd:V.natDegree=U.natDegree:=natDegree_C_mul gn
 have de:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 have jd:J.natDegree=e.natDegree+D0:=by
  apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^j by positivity)
  rw[num,Nat.mul_add,hD,de,Nat.add_comm]
 have red:IsCoprime J e:=by
  have rr:=A.second_G_reduced B
  rw[gd,ed] at rr
  exact (IsCoprime.pow_iff (by positivity) (by positivity)).mp rr
 have loc:V=Ndom*e^(2^(j+2))+J^(2^(j+2)):=by
  have loc:Ndom*B.den ^ 4=(C A.gamma)^4*U+(A.secondG B)^4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,show (2:ℕ)^j*4=2^(j+2) by rw[pow_add];rfl] at loc
  unfold V g
  rw[map_pow]
  linear_combination -loc-J ^ (2 ^ (j+2))*CharTwo.two_eq_zero (R:=K[X])
 have redU:IsCoprime V (e^(2^(j+2))):=by
  have r:IsCoprime (J^(2^(j+2))) (e^(2^(j+2))):=red.pow
  obtain ⟨u,v,eq⟩:=r
  refine ⟨u,v-u*Ndom,?_⟩
  rw[loc]
  linear_combination eq
 have ej:J=linear emb hi*e+a:=by
  unfold a
  linear_combination -(linear emb hi*e)*CharTwo.two_eq_zero (R:=K[X])
 have eu:V=linear emb lo*e^(2^(j+2))+a^(2^(j+2)):=by
  unfold a
  rw[loc,split,add_pow_char_pow _ _ 2,mul_pow]
  ring
 have du:V.natDegree=max (2^(j+2)*e.natDegree+2^(j+2)/2) (2^(j+2)*a.natDegree):=by
  have dx:=A.locator_degree_exact_6422 B j J e gd ed (linear emb lo) (linear emb hi) ld split
  rw[vd]
  change (alphaY (C A.eta) B.num B.den).natDegree=_
  rw[dx,de,show (2:ℕ)^(j+2)=2^j*4 by rw[pow_add];rfl,
   show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
   Nat.add_comm]
 have frame:Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a :=
  ⟨rfl,⟨j+2,rfl⟩,jn,en,un,red,redU,add_linear _ _,add_linear _ _,ej,eu,jd,du⟩
 refine ⟨S,a,frame,rfl,rfl,vd,de,?_⟩
 intro M hm
 rw[gd]
 exact frame.bound j U ys g rfl hm sites
theorem joint8Common73 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (wn:(J*e).derivative≠0) (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  62700 ≤ U.natDegree ∨
  96*Mass (A.secondG B) U sites ≤ 2097152+33*(U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
 intro U
 by_cases d:62700≤U.natDegree
 ·exact Or.inl d
 right
 obtain ⟨S,a,f,sj,se,dy,dz,bound⟩:=prepareCommon73 A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (linear_degree emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have l1:(linear emb low3).coeff 1≠0:=by
  rw[show 1=(2:ℕ)^0 by decide,coeff_linear]
  exact (map_ne_zero_iff emb (emb).injective).mpr (by decide +kernel)
 have dn:(S.J*S.e).derivative≠0:=by rwa[sj,se]
 have cut:=Common73.degree73 f dn l1 (by omega)
 change B.den.natDegree=8*S.e.natDegree at dz
 have le:=bound _ (f.witness cut)
 omega
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end
