import ProximityPrize.SubmissionBinaryLower.TAsymJet70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators Classical
noncomputable section
namespace uAny
variable {F:Type} [Field F] [CharP F 2]
def jet (p:F[X]):F[X][X]:=taylor Polynomial.X (p.map C)
theorem jet_coeff (p:F[X]) (i:ℕ) :
  (jet p).coeff i=hasseDeriv i p:=by
 rw[jet,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]
theorem jet_zero (p:F[X]):(jet p).coeff 0=p:=by
 rw[jet_coeff,hasseDeriv_zero];rfl
def line (l a:F[X]):F[X][X]:=l.map C*jet a
theorem line_eval {K:Type} [Field K] (ι:F →+* K) (x:K) (l a:F[X]) (i:ℕ) :
  (((line l a).coeff i).map ι).eval x =
    ((l.map ι)*taylor x (a.map ι)).coeff i:=by
 let f:F[X] →+* K:=eval₂RingHom ι x
 have cf:f.comp C=ι:=by ext y;simp[f]
 rw[eval_map]
 change f ((line l a).coeff i)=_
 rw[←coeff_map,line,jet,Polynomial.map_mul,map_taylor,Polynomial.map_map,
   Polynomial.map_map,cf,show f Polynomial.X=x by simp[f]]
private theorem line_ne {K:Type} [Field K] (ι:F →+* K) (x:K) (l a:F[X])
   (az:a≠0) (l0:l.coeff 0=0) (l1:l.coeff 1≠0) :
   ((line l a).coeff (1+rootMultiplicity x (a.map ι)) |>.map ι).eval x ≠ 0:=by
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
theorem jIY {K:Type} [Field K] (x:K) (p:K[X]) (dn:p.derivative≠0) :
    rootMultiplicity x p<=rootMultiplicity x p.derivative+1:=by
 generalize h:rootMultiplicity x p=n
 cases n with
 | zero=>omega
 | succ n=>
  have dv:(Polynomial.X-C x)^(n+1)∣p:=h ▸ pow_rootMultiplicity_dvd p x
  obtain ⟨q,e⟩:=dv
  suffices n<=rootMultiplicity x p.derivative by omega
  apply (le_rootMultiplicity_iff dn).mpr
  rw[e,derivative_mul,derivative_pow,Nat.add_sub_cancel,pow_succ]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  ·exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
theorem charge (l a u:F[X]) (az:a≠0) (wn:u.derivative≠0) (dv:a∣u)
    (l0:l.coeff 0=0) (l1:l.coeff 1≠0)
    (sm:∀ i:ℕ,i<=31->a∣u.derivative*(line l a).coeff i) :
    30*a.natDegree<=31*u.derivative.natDegree:=by
 let K:=AlgebraicClosure F
 let ι:F →+* K:=algebraMap F K
 let A:=a.map ι
 let W:=u.derivative.map ι
 have an:A≠0:=Polynomial.map_ne_zero az
 have nw:W≠0:=Polynomial.map_ne_zero wn
 have un:u≠0:=by intro h;rw[h,map_zero] at wn;contradiction
 have cmp (x:K):30*rootMultiplicity x A<=31*rootMultiplicity x W:=by
  by_cases smal:rootMultiplicity x A<=30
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
  have le:rootMultiplicity x A<=rootMultiplicity x (u.map ι):=
    rootMultiplicity_le_rootMultiplicity_of_dvd (Polynomial.map_ne_zero un) (Polynomial.map_dvd ι dv) x
  have bound:=jIY x (u.map ι) (by rw[derivative_map];exact nw)
  rw[derivative_map] at bound
  change _<=rootMultiplicity x W+1 at bound
  omega
 have div:A^30∣W^31:=by
  rw[(IsAlgClosed.splits _).dvd_iff_roots_le_roots (pow_ne_zero 30 an) (pow_ne_zero 31 nw),Multiset.le_iff_count]
  intro x
  rw[count_roots,count_roots,order_pow x A an,order_pow x W nw]
  exact cmp x
 have le:=natDegree_le_of_dvd div (pow_ne_zero 31 nw)
 unfold A W at le
 rwa[natDegree_pow,natDegree_pow,natDegree_map,natDegree_map] at le
theorem jet_mul (p q:F[X]):jet (p*q)=jet p*jet q:=by
 rw[jet,Polynomial.map_mul,taylor_mul];rfl
theorem jet_add (p q:F[X]):jet (p+q)=jet p+jet q:=by
 rw[jet,Polynomial.map_add,map_add];rfl
theorem jet_pow (p:F[X]) (n:ℕ):jet (p^n)=(jet p)^n:=by
 rw[jet,Polynomial.map_pow,taylor_pow];rfl
theorem jet_lin {h:F[X]} (add:YKW h):jet h=h.map C+C h:=by
 let φ:F →+* F[X][X]:=C.comp C
 have hh:=add _ φ Polynomial.X (C Polynomial.X)
 have hx:h.eval₂ φ Polynomial.X=h.map C:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
   eval_map,eval₂_C_X]
 have hy:h.eval₂ φ (C Polynomial.X)=C h:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
   eval_map,eval₂_at_apply,eval_map,eval₂_C_X]
 rw[hx,hy,eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],eval_map] at hh
 exact hh
theorem jIz {R:Type} [CommRing R] (u v:R[X]) :
  (u*v).coeff 1=u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>u.coeff i*v.coeff j) 1]
 simp [Finset.sum_range_succ]
theorem lin_zero {h:F[X]} (add:YKW h):h.coeff 0=0:=by
 have t:=congrArg (fun p:F[X][X]=>p.coeff 0) (jet_lin add)
 simp only[jet_zero,coeff_add,coeff_map,coeff_C_zero] at t
 exact C_injective (add_right_cancel (t.symm.trans (zero_add _).symm) |>.trans (map_zero C).symm)
def beam (J e B:F[X]):F[X][X]:=(C e*jet J-C J*jet e)*jet B
theorem beam_one (J e B:F[X]) :
   (beam J e B).coeff 1=(J*e).derivative*B:=by
 rw[beam,jIz,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  jet_zero,jet_zero,jet_zero,jet_coeff J,jet_coeff e,hasseDeriv_one,derivative_mul]
 linear_combination -(J*e.derivative*B)*CharTwo.two_eq_zero (R:=F[X])
theorem line_one (l A:F[X]) (l0:l.coeff 0=0) :
  (line l A).coeff 1=C (l.coeff 1)*A:=by
 rw[line,jIz,coeff_map,coeff_map,l0,map_zero,zero_mul,zero_add,jet_zero]
def Small (p:F[X][X]) (n:ℕ):Prop:= ∀ i,(p.coeff i).natDegree<=n
theorem Small.jetS (p:F[X]):Small (jet p) p.natDegree:=by
 intro i
 rw[jet_coeff]
 exact (natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _)
theorem Small.row (p:F[X]):Small (p.map C) 0:=by
 intro i;rw[coeff_map,natDegree_C]
theorem Small.fixed (p:F[X]):Small (C p) p.natDegree:=by
 intro i;rw[coeff_C];split <;> simp
theorem Small.mul {p q:F[X][X]} {a b:ℕ} (h:Small p a) (k:Small q b):Small (p*q) (a+b):=by
 intro i
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact natDegree_mul_le.trans (Nat.add_le_add (h _) (k _))
theorem Small.plus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
  (ha:a<=c) (hb:b<=c):Small (p+q) c:=by
 intro i
 rw[coeff_add]
 exact (natDegree_add_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))
theorem Small.minus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
  (ha:a<=c) (hb:b<=c):Small (p-q) c:=by
 intro i
 rw[coeff_sub]
 exact (natDegree_sub_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))
theorem jIC (J e B h p:F[X]) (eq:J=h*e+p) (add:YKW h) :
   Small (beam J e B) (e.natDegree+max e.natDegree p.natDegree+B.natDegree):=by
 have quot:C e*jet J-C J*jet e =
   (C e*h.map C*jet e+C e*jet p) - C p*jet e:=by
  rw[eq,jet_add,jet_mul,jet_lin add,map_add,map_mul];ring
 rw[beam,quot]
 apply Small.mul _ (Small.jetS B)
 apply Small.minus _ ((Small.fixed p).mul (Small.jetS e)) le_rfl (by omega)
 exact (((Small.fixed e).mul (Small.row h)).mul (Small.jetS e)).plus
  ((Small.fixed e).mul (Small.jetS p)) (by omega) (by omega)
theorem jIZ (l A:F[X]):Small (line l A) A.natDegree:=by
 simpa [line] using (Small.row l).mul (Small.jetS A)
theorem jet_freeze (p:F[X]) :
  ∃ q:F[X][X],jet (p^32)=C (p^32)+Polynomial.X^32*q:=by
 have dv:Polynomial.X ∣ jet p - C p:=by rw[X_dvd_iff,coeff_sub,jet_zero,coeff_C_zero,sub_self]
 obtain ⟨q,eq⟩:=dv
 refine ⟨q^32,?_⟩
 rw[jet_pow,sub_eq_iff_eq_add.mp eq,show (32:ℕ)=2^5 by decide,
  add_pow_char_pow _ _ 2,mul_pow,map_pow,add_comm]
theorem jet_fiber (e p U l:F[X]) (uu:U=l*e^32+p^32) (add:YKW l) :
  ∃ q:F[X][X],jet U=C U+l.map C*C (e^32)+Polynomial.X^32*q:=by
 obtain ⟨a,ha⟩:=jet_freeze e
 obtain ⟨b,hb⟩:=jet_freeze p
 refine ⟨jet l*a+b,?_⟩
 rw[uu,jet_add,jet_mul,ha,hb,jet_lin add,map_add,map_mul];ring
theorem residue (e J U l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
   (uu:U=l*e^32+p^32) (add:YKW l) (i:ℕ) (hi:i<32) :
   G∣(beam J e B).coeff i - e^33*(line l A).coeff i:=by
 obtain ⟨q,eq⟩:=jet_fiber e p U l uu add
 have step:jet J*jet B=jet U*jet A:=by rw[gg,jj,jet_mul,jet_mul];ring
 let t:=C e*C B*jet A - C A*jet e*jet B
 have mod:beam J e B-C (e^33)*line l A =
    C G*t+Polynomial.X^32*(C e*q*jet A):=by
  unfold t beam line
  rw[sub_mul,mul_assoc (C e),step,eq,gg,jj,map_mul,map_mul,map_pow,map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) mod
 simp only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt hi),add_zero] at h
 exact ⟨_,h⟩
theorem jJ0 (G v w:F[X]) (gn:G≠0) (dv:G∣v-w)
  (le:v.natDegree<G.natDegree) (lt:w.natDegree<G.natDegree):v=w:=by
 apply sub_eq_zero.mp
 by_contra h
 have ge:=natDegree_le_of_dvd dv h
 exact (not_le.mpr ((natDegree_sub_le _ _).trans_lt (max_lt le lt))) ge
theorem common (J e U h l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
   (uu:U=l*e^32+p^32) (add:YKW l) (eq:J=h*e+p) (high:YKW h)
   (gn:G≠0) (an:A≠0) (ab:IsCoprime A B) (wn:(J*e).derivative≠0) (l1:l.coeff 1≠0)
   (cost:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree) :
   30*A.natDegree<=31*(J*e).derivative.natDegree:=by
 have l0:=lin_zero add
 refine charge l A (J*e) an wn (dvd_mul_of_dvd_left (by rw[jj];exact dvd_mul_left _ _) _) l0 l1 ?_
 intro i hi
 let R:=beam J e B
 let L:=line l A
 have res (k:ℕ) (hk:k<32):G∣R.coeff k-e^33*L.coeff k:=residue e J U l p G A B jj gg uu add k hk
 have dv:G∣R.coeff i*L.coeff 1 - R.coeff 1*L.coeff i:=by
  have t:=dvd_sub (dvd_mul_of_dvd_left (res i (by omega)) (L.coeff 1))
   (dvd_mul_of_dvd_left (res 1 (by decide)) (L.coeff i))
  convert t using 1
  ring
 have top (k m:ℕ):(R.coeff k*L.coeff m).natDegree<G.natDegree:=
  natDegree_mul_le.trans_lt ((Nat.add_le_add (jIC J e B h p eq high k) (jIZ l A m)).trans_lt cost)
 have ex:=jJ0 _ _ _ gn dv (top i 1) (top 1 i)
 unfold L R at ex
 rw[line_one l A l0,beam_one] at ex
 apply ab.dvd_of_dvd_mul_left
 rw[←mul_assoc,mul_comm B,←ex]
 exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
theorem jIW (J U:F[X]) (jn:J≠0) :
  ∃ G A B m n:F[X],G≠0/\J=G*A/\U=G*B/\IsCoprime A B/\G=J*m+U*n:=by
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
theorem jIX {S:Source F} {h l p:F[X]} (f:Frame S 32 65536 h l p)
    (wn:(S.J*S.e).derivative≠0) (l1:l.coeff 1≠0)
    (hi:991*S.U.natDegree+32*S.e.natDegree < 30*2097152):Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 obtain ⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=jIW S.J S.U f.jn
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
  have wd:=jIC S.J S.e 1 h p f.ej f.high 1
  rw[beam_one,mul_one,natDegree_one,add_zero] at wd
  omega
 intro R _ _ σ x y nil hj hu _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[hj,hu,zero_mul,zero_mul,add_zero]
private theorem a8 (i:ℕ) (p q:F[X]):
  uoI.residue 32 i (p*q^32)=uoI.residue 32 i p*q^32:=by
 ext n
 rw[uoI.coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^32).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  have hz:(q^(2^5)).coeff v≠0:=by simpa using z
  obtain ⟨k,hk,_⟩:=ucG.uiL q 5 v hz
  norm_num at hk
  rw[uoI.coeff_residue,ite_eq_left (show u%32=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^32).coeff v=0
 ·rw[z,mul_zero]
 have hz:(q^(2^5)).coeff v≠0:=by simpa using z
 obtain ⟨k,hk,_⟩:=ucG.uiL q 5 v hz
 norm_num at hk
 rw[uoI.coeff_residue,ite_eq_right (show u%32≠i by omega),zero_mul]
private theorem ai [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],uoI.residue 32 i p=Polynomial.X^i*q^32:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[uoI.residue_add,ea,eb,show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%32=i
  ·have h:uoI.residue 32 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[uoI.coeff_residue,eq]
    simp[uoI.coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[5]) c
   have d:z^32=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 5
   refine ⟨C z*Polynomial.X^(n/32),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/32*32=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(32:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[uoI.coeff_residue,eq]
  simp[uoI.coeff_residue,coeff_monomial,k]
private theorem a7 [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],uoI.residue 32 i p=Polynomial.X^i*q^32/\(q≠0->i+32*q.natDegree<=p.natDegree)/\32*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=ai i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(uoI.residue 32 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[uoI.coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 exact ⟨fun _=>bound,by omega⟩
private theorem a9 (p:F[X]):
  (∑ i∈Finset.range 32,uoI.residue 32 i p)=p:=by
 ext n
 rw[finsetSum_coeff,Finset.sum_eq_single (n%32)]
 ·rw[uoI.coeff_residue,if_pos rfl]
 ·intro b _ hb
  rw[uoI.coeff_residue,if_neg (Ne.symm hb)]
 ·intro h;exact False.elim (h (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))))
theorem jIO [PerfectRing F 2] (η:_root_.BF64→+* F)
    {S:Source F} {p:F[X]}
    (f:Frame S 32 65536 (ucw.linear η ucw.kGy) (ucw.linear η ucw.kGx) p)
    (wn:(S.J*S.e).derivative≠0) (l1:(ucw.linear η ucw.kGx).coeff 1≠0)
    (hU:S.U.natDegree<64512) (he:S.e.natDegree<1000) :
    Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 by_cases lo:991*S.U.natDegree+32*S.e.natDegree<30*2097152
 ·exact jIX f wn l1 lo
 obtain ⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=jIW S.J S.U f.jn
 have an:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have bn:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 refine ⟨1,by decide,G,gn,?_,?_⟩
 ·by_contra hp
  have uu:S.U=ucw.linear η ucw.kGx*S.e^32+p^32:=by rw[f.eu,f.len]
  have cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
  have ch:=common S.J S.e S.U (ucw.linear η ucw.kGy) (ucw.linear η ucw.kGx) p G A B jj gg uu f.low f.ej f.high gn an ab wn l1 cost
  have wd:=jIC S.J S.e 1 (ucw.linear η ucw.kGy) p f.ej f.high 1
  rw[beam_one,mul_one,natDegree_one,add_zero] at wd
  have hp_lo:1983<=p.natDegree:=by omega
  have hp_hi:p.natDegree<=2015:=by omega
  have hA_hi:A.natDegree<=3114:=by omega
  have hBe_hi:(B*S.e).natDegree<=2058:=by
   rw[natDegree_mul bn f.en];omega
  have copAe:IsCoprime A S.e:=by
   have h1:=f.red
   rw[jj] at h1
   exact h1.of_mul_left_right
  have copABe:IsCoprime A (B*S.e):=ab.mul_right copAe
  let rowY:=ucw.linear η A73.rowY
  let rowH:=ucw.linear η A73.rowH
  let lowL:=ucw.linear η ucw.kGx
  have dY:rowY.natDegree=16:=(A73.unt (η:=η)).dy
  have dL:lowL.natDegree=16:=(A73.unt (η:=η)).dl
  have dH:rowH.natDegree=2048:=A73.degH67 (η:=η)
  have a_:rowH≠0:=by intro z;rw[z,natDegree_zero] at dH;omega
  have aK:lowL≠0:=by intro z;rw[z,natDegree_zero] at dL;omega
  have aD:ucw.linear η ucw.kGy=rowY+rowH^32:=A73.high67 (η:=η)
  have aX:A*S.U=B*S.J:=by rw[gg,jj];ring
  have rel:A*p^32+(B*S.e)*rowH^32+(A*lowL)*S.e^32=B*(p+rowY*S.e):=by
   have h1:=aX
   rw[uu,f.ej,aD] at h1
   linear_combination h1+B*S.e*rowH^32*CharTwo.two_eq_zero (R:=F[X])
  have dPY:(p+rowY*S.e).natDegree=p.natDegree:=by
   have h1:(rowY*S.e).natDegree<=16+S.e.natDegree:=natDegree_mul_le.trans (by rw[dY])
   exact natDegree_add_eq_left_of_natDegree_lt (by omega)
  have hBPY_hi:(B*(p+rowY*S.e)).natDegree<=4073:=by
   apply natDegree_mul_le.trans
   rw[dPY];omega
  let a (i:ℕ):F[X]:=(a7 i A).choose
  let b (i:ℕ):F[X]:=(a7 i (B*S.e)).choose
  let c (i:ℕ):F[X]:=(a7 i (A*lowL)).choose
  let d (i:ℕ):F[X]:=(a7 i (B*(p+rowY*S.e))).choose
  have ha (i:ℕ):uoI.residue 32 i A=Polynomial.X^i*(a i)^32/\(a i≠0->i+32*(a i).natDegree<=A.natDegree)/\32*(a i).natDegree<=A.natDegree:=(a7 i A).choose_spec
  have hb (i:ℕ):uoI.residue 32 i (B*S.e)=Polynomial.X^i*(b i)^32/\(b i≠0->i+32*(b i).natDegree<=(B*S.e).natDegree)/\32*(b i).natDegree<=(B*S.e).natDegree:=(a7 i (B*S.e)).choose_spec
  have hc (i:ℕ):uoI.residue 32 i (A*lowL)=Polynomial.X^i*(c i)^32/\(c i≠0->i+32*(c i).natDegree<=(A*lowL).natDegree)/\32*(c i).natDegree<=(A*lowL).natDegree:=(a7 i (A*lowL)).choose_spec
  have hd (i:ℕ):uoI.residue 32 i (B*(p+rowY*S.e))=Polynomial.X^i*(d i)^32/\(d i≠0->i+32*(d i).natDegree<=(B*(p+rowY*S.e)).natDegree)/\32*(d i).natDegree<=(B*(p+rowY*S.e)).natDegree:=(a7 i (B*(p+rowY*S.e))).choose_spec
  have da (i:ℕ):(a i).natDegree<=97:=by have:=(ha i).2.2;omega
  have dc (i:ℕ):(c i).natDegree<=97:=by
   have:=(hc i).2.2
   have h1:(A*lowL).natDegree<=3130:=natDegree_mul_le.trans (by rw[dL];omega)
   omega
  have dd (i:ℕ):(d i).natDegree<=127:=by have:=(hd i).2.2;omega
  have lin_eq (i:ℕ):a i*p+b i*rowH=c i*S.e+d i:=by
   have aH:=congrArg (uoI.residue 32 i) rel
   rw[uoI.residue_add,uoI.residue_add,a8,a8,a8,
      (ha i).1,(hb i).1,(hc i).1,(hd i).1] at aH
   have aR:Polynomial.X^i*(a i*p+b i*rowH+c i*S.e+d i)^32=0:=by
    rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
       add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow]
    linear_combination aH+Polynomial.X^i*(d i)^32*CharTwo.two_eq_zero (R:=F[X])
   have hz:(a i*p+b i*rowH+c i*S.e+d i)^32=0:=
     (mul_eq_zero.mp aR).resolve_left (pow_ne_zero _ X_ne_zero)
   have aZ:a i*p+b i*rowH+c i*S.e+d i=0:=eq_zero_of_pow_eq_zero hz
   linear_combination aZ - (c i*S.e+d i)*CharTwo.two_eq_zero (R:=F[X])
  have cross (i j:ℕ):a i*b j=a j*b i:=by
   have h1:(a i*b j+a j*b i)*rowH=a j*(c i*S.e+d i)+a i*(c j*S.e+d j):=by
    have ei:=lin_eq i;have ej:=lin_eq j
    linear_combination a j*ei+a i*ej - (a j*a i*p)*CharTwo.two_eq_zero (R:=F[X])
   have drhs:(a j*(c i*S.e+d i)+a i*(c j*S.e+d j)).natDegree<2048:=by
    have hci (k:ℕ):(c k*S.e+d k).natDegree<=1096:=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by have:=dc k;omega)) (by have:=dd k;omega))
    exact (natDegree_add_le _ _).trans_lt (max_lt
      (natDegree_mul_le.trans_lt (by have:=da j;have:=hci i;omega))
      (natDegree_mul_le.trans_lt (by have:=da i;have:=hci j;omega)))
   have hz:a i*b j+a j*b i=0:=by
    by_contra nz
    have aO:=natDegree_mul nz a_
    rw[h1,dH] at aO;omega
   linear_combination hz - a j*b i*CharTwo.two_eq_zero (R:=F[X])
  let j:=A.natDegree%32
  have ak:a j≠0:=by
   intro z
   have h1:(uoI.residue 32 j A).coeff A.natDegree=0:=by
    rw[(ha j).1,z,zero_pow (by decide),mul_zero,coeff_zero]
   rw[uoI.coeff_residue,if_pos rfl] at h1
   exact leadingCoeff_ne_zero.mpr an h1
  have aq:A*(b j)^32=(B*S.e)*(a j)^32:=by
   calc A*(b j)^32
       = (∑ i∈Finset.range 32,uoI.residue 32 i A)*(b j)^32:=by rw[a9]
     _ = ∑ i∈Finset.range 32,Polynomial.X^i*(a i*b j)^32:=by
          rw[Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
          rw[(ha i).1,mul_pow];ring
     _ = ∑ i∈Finset.range 32,Polynomial.X^i*(a j*b i)^32:=by
          apply Finset.sum_congr rfl;intro i _;rw[cross i j]
     _=(∑ i∈Finset.range 32,uoI.residue 32 i (B*S.e))*(a j)^32:=by
          rw[Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
          rw[(hb i).1,mul_pow];ring
     _=(B*S.e)*(a j)^32:=by rw[a9]
  have aI:A∣(a j)^32:=copABe.dvd_of_dvd_mul_left ⟨(b j)^32,aq.symm⟩
  have hdeg_le:A.natDegree<=32*(a j).natDegree:=by
   have h1:=natDegree_le_of_dvd aI (pow_ne_zero _ ak)
   rwa[natDegree_pow] at h1
  have hdeg_ge:=((ha j).2.1 ak)
  have hj0:j=0:=by omega
  have aP:A.natDegree=32*(a j).natDegree:=by omega
  obtain ⟨q0,hq0⟩:=aI
  have am:q0≠0:=by intro z;rw[z,mul_zero] at hq0;exact pow_ne_zero _ ak hq0
  have aA:q0.natDegree=0:=by
   have h1:=congrArg natDegree hq0
   rw[natDegree_pow,natDegree_mul an am] at h1;omega
  let lam:=q0.coeff 0
  have aw:q0=C lam:=eq_C_of_natDegree_eq_zero aA
  have al:lam≠0:=by intro z;apply am;rw[aw,z,map_zero]
  have ao:(a j)^32=C lam*A:=by rw[hq0,aw,mul_comm]
  have ap:(b j)^32=C lam*(B*S.e):=by
   apply mul_left_cancel₀ an
   rw[aq,ao];ring
  have aJ:(a j*p+b j*rowH)^32+(a j)^32*lowL*S.e^32=C lam*B*(p+rowY*S.e):=by
   have h32:(a j*p+b j*rowH)^32=(a j)^32*p^32+(b j)^32*rowH^32:=by
    rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow]
   rw[h32,ao,ap]
   linear_combination C lam*rel
  have hBe32:(B.natDegree+S.e.natDegree)%32=0:=by
   have h1:=congrArg natDegree ap
   rw[natDegree_pow,natDegree_C_mul al,natDegree_mul bn f.en] at h1;omega
  have aG:(C lam*B*(p+rowY*S.e)).natDegree=B.natDegree+p.natDegree:=by
   have aF:p+rowY*S.e≠0:=by intro z;rw[z,natDegree_zero] at dPY;omega
   rw[mul_assoc,natDegree_C_mul al,natDegree_mul bn aF,dPY]
  have hT2_ne:(a j)^32*lowL*S.e^32≠0:=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ ak) aK) (pow_ne_zero _ f.en)
  have aC:((a j)^32*lowL*S.e^32).natDegree=A.natDegree+16+32*S.e.natDegree:=by
   rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ ak) aK) (pow_ne_zero _ f.en),
      natDegree_mul (pow_ne_zero _ ak) aK,natDegree_pow,natDegree_pow,dL,←aP]
  have aB:((a j*p+b j*rowH)^32).natDegree=32*(a j*p+b j*rowH).natDegree:=natDegree_pow _ _
  have av:((a j*p+b j*rowH)^32).natDegree≠((a j)^32*lowL*S.e^32).natDegree:=by omega
  have aQ:=A73.dom67 av
  rw[aJ,aG,aB,aC] at aQ
  omega
 intro R _ _ σ x y nil hj hu _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[hj,hu,zero_mul,zero_mul,add_zero]
end uAny
end
end ProximityPrize.SubmissionBinaryLower.ucG
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
private theorem aj (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L)
  (lo hi:List BF64) (D0:ℕ) (hD:2^j*D0=524288)
  (ld:(linear emb lo).natDegree=2^(j+1))
  (split:Ndom=linear emb lo+(linear emb hi)^(2^(j+2))) :
  let U:=k3t (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a/\
   S.J=J/\S.e=e/\
   S.U.natDegree=U.natDegree/\B.den.natDegree=2^j*S.e.natDegree/\
   ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ):=by
 intro U
 let a:=J+linear emb hi*e
 let g:=A.gamma^4
 let V:=C g*U
 let S:Source K:=⟨e,J,V,2^(j+2)⟩
 have ys:U.Separable:=uic (c:=C A.eta) B.coprime
 have gn:g≠0:=pow_ne_zero _ A.gamma_ne
 have un:V≠0:=mul_ne_zero (C_ne_zero.mpr gn) ys.ne_zero
 have vd:V.natDegree=U.natDegree:=natDegree_C_mul gn
 have de:B.den.natDegree=2^j*e.natDegree:=by rw[ed,natDegree_pow]
 have jd:J.natDegree=e.natDegree+D0:=by
  apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^j by positivity)
  rw[num,Nat.mul_add,hD,de,Nat.add_comm]
 have red:IsCoprime J e:=by
  have rr:=A.u8l B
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
  have dx:=A.u0d B j J e gd ed (linear emb lo) (linear emb hi) ld split
  rw[vd]
  change (k3t (C A.eta) B.num B.den).natDegree=_
  rw[dx,de,show (2:ℕ)^(j+2)=2^j*4 by rw[pow_add];rfl,
   show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
   Nat.add_comm]
 have frame:Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a:=
  ⟨rfl,⟨j+2,rfl⟩,jn,en,un,red,redU,add_linear _ _,add_linear _ _,ej,eu,jd,du⟩
 refine ⟨S,a,frame,rfl,rfl,vd,de,?_⟩
 intro M hm
 rw[gd]
 exact frame.bound j U ys g rfl hm sites
theorem Kfu (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (wn:(J*e).derivative≠0) (sites:Finset L):
  let U:=k3t (C A.eta) B.num B.den
  (30*2097152<=991*U.natDegree+4*B.den.natDegree/\(64512<=U.natDegree\/8000<=B.den.natDegree))\/
  96*kz0 (A.secondG B) U sites<=2097152+33*(U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,sj,se,dy,dz,bound⟩:=aj A B 3 J e jn en gd ed num sites kGx kGy 65536
  (by decide) (udv emb kGx 4 (by decide) (by decide +kernel)) kGB
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=8*S.e.natDegree at dz
 by_cases d:30*2097152<=991*U.natDegree+4*B.den.natDegree/\(64512<=U.natDegree\/8000<=B.den.natDegree)
 ·exact .inl d
 right
 change ∀ M:ℕ,Witness S M->kz0 (A.secondG B) U sites<=(M:ℤ) at bound
 have l1:(linear emb kGx).coeff 1≠0:=by
  rw[show 1=(2:ℕ)^0 by decide,uek]
  exact (map_ne_zero_iff emb (emb).injective).mpr (by decide +kernel)
 have dn:(S.J*S.e).derivative≠0:=by rwa[sj,se]
 by_cases hi:991*S.U.natDegree+32*S.e.natDegree<30*2097152
 ·have cut:=uAny.jIX f dn l1 hi
  have le:=bound _ (f.witness cut)
  omega
 ·have cut:=uAny.jIO emb f dn l1 (by omega) (by omega)
  have le:=bound _ (f.witness cut)
  omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
