import ProximityPrize.SubmissionBinaryLower.TAsymJet70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1100000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators Classical
noncomputable section
namespace uAny
variable {F:Type} [Field F] [CharP F 2]

/--Coefficients of the expansion at a variable base jJ. -/
def oI (p:F[X]):F[X][X]:=taylor Polynomial.X (p.map C)

theorem Dml (p:F[X]) (i:ℕ):
    (oI p).coeff i=hasseDeriv i p:=by
 rw[oI,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]

theorem DaE (p:F[X]):(oI p).coeff 0=p:=by
 rw[Dml,hasseDeriv_zero];rfl

def line (l a:F[X]):F[X][X]:=l.map C*oI a

theorem LIt {K:Type} [Field K] (ι:F→+*K) (x:K) (l a:F[X]) (i:ℕ):
    (((line l a).coeff i).map ι).eval x=
      ((l.map ι)*taylor x (a.map ι)).coeff i:=by
 let f:F[X]→+*K:=eval₂RingHom ι x
 have cf:f.comp C=ι:=by ext y;simp[f]
 rw[eval_map]
 change f ((line l a).coeff i)=_
 rw[←coeff_map,line,oI,Polynomial.map_mul,map_taylor,Polynomial.map_map,
     Polynomial.map_map,cf,show f Polynomial.X=x by simp[f]]

private theorem FnQ {K:Type} [Field K] (ι:F→+*K) (x:K) (l a:F[X])
    (az:a≠0) (l0:l.coeff 0=0) (l1:l.coeff 1≠0):
    ((line l a).coeff (1+rootMultiplicity x (a.map ι)) |>.map ι).eval x ≠ 0:=by
 have c1:(l.map ι).coeff 1≠0:=by rw[coeff_map];exact (map_ne_zero_iff ι ι.injective).mpr l1
 have ln:l.map ι≠0:=by intro h;rw[h,coeff_zero] at c1;contradiction
 have d:(l.map ι).natTrailingDegree=1:=by
  have p:=natTrailingDegree_le_of_ne_zero c1
  have q:=natTrailingDegree_ne_zero.mpr ⟨ln,by rw[coeff_map,l0,map_zero]⟩
  omega
 have tn:taylor x (a.map ι)≠0:=fun e=>Polynomial.map_ne_zero (f:=ι) az ((taylor_eq_zero _ _).mp e)
 rw[LIt,rootMultiplicity_eq_natTrailingDegree,←taylor_apply,←d,←natTrailingDegree_mul ln tn]
 exact coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero ln tn)

theorem order_pow {K:Type} [Field K] (x:K) (p:K[X]) (hn:p≠0) (n:ℕ):
    rootMultiplicity x (p^n)=n*rootMultiplicity x p:=by
 induction n with
 | zero=>simp
 | succ i ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i hn) hn),ih,Nat.succ_mul]

theorem Rsm {K:Type} [Field K] (x:K) (p:K[X]) (dn:p.derivative≠0):
    rootMultiplicity x p≤rootMultiplicity x p.derivative+1:=by
 generalize h:rootMultiplicity x p=n
 cases n with
 | zero=>omega
 | succ n=>
  have dv:(Polynomial.X-C x)^(n+1)∣p:=h ▸ pow_rootMultiplicity_dvd p x
  obtain ⟨q,e⟩:=dv
  suffices n≤rootMultiplicity x p.derivative by omega
  apply (le_rootMultiplicity_iff dn).mpr
  rw[e,derivative_mul,derivative_pow,Nat.add_sub_cancel,pow_succ]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  ·exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/--If the first six local coefficients are RA by W,only roots of
multiplicity at least six can cost an extra unit. -/
theorem charge (l a u:F[X]) (az:a≠0) (wn:u.derivative≠0) (dv:a∣u)
    (l0:l.coeff 0=0) (l1:l.coeff 1≠0)
    (sm:∀ i:ℕ,i≤31→a∣u.derivative*(line l a).coeff i):
    30*a.natDegree≤31*u.derivative.natDegree:=by
 let K:=AlgebraicClosure F
 let ι:F→+*K:=algebraMap F K
 let A:=a.map ι
 let W:=u.derivative.map ι
 have an:A≠0:=Polynomial.map_ne_zero az
 have nw:W≠0:=Polynomial.map_ne_zero wn
 have un:u≠0:=by intro h;rw[h,map_zero] at wn;contradiction
 have cmp (x:K):30*rootMultiplicity x A≤31*rootMultiplicity x W:=by
  by_cases smal:rootMultiplicity x A≤30
  ·let i:=1+rootMultiplicity x A
   let b:=((line l a).coeff i).map ι
   have be:b.eval x≠0:=FnQ ι x l a az l0 l1
   have bn:b≠0:=by intro z;rw[z,eval_zero] at be;contradiction
   have dd:A∣W*b:=by
    have h:=Polynomial.map_dvd ι (sm i (by unfold i;omega))
    rw[Polynomial.map_mul] at h;exact h
   have le:=rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero nw bn) dd x
   rw[rootMultiplicity_mul (mul_ne_zero nw bn),rootMultiplicity_eq_zero (show ¬b.IsRoot x from be)] at le
   omega
  have le:rootMultiplicity x A≤rootMultiplicity x (u.map ι):=
    rootMultiplicity_le_rootMultiplicity_of_dvd (Polynomial.map_ne_zero un) (Polynomial.map_dvd ι dv) x
  have bound:=Rsm x (u.map ι) (by rw[derivative_map];exact nw)
  rw[derivative_map] at bound
  change _≤rootMultiplicity x W+1 at bound
  omega
 have div:A^30∣W^31:=by
  rw[(IsAlgClosed.splits _).dvd_iff_roots_le_roots (pow_ne_zero 30 an) (pow_ne_zero 31 nw),Multiset.le_iff_count]
  intro x
  rw[count_roots,count_roots,order_pow x A an,order_pow x W nw]
  exact cmp x
 have le:=natDegree_le_of_dvd div (pow_ne_zero 31 nw)
 unfold A W at le
 rwa[natDegree_pow,natDegree_pow,natDegree_map,natDegree_map] at le

theorem EXh (p q:F[X]):oI (p*q)=oI p*oI q:=by
 rw[oI,Polynomial.map_mul,taylor_mul];rfl

theorem HXD (p q:F[X]):oI (p+q)=oI p+oI q:=by
 rw[oI,Polynomial.map_add,map_add];rfl

theorem LRp (p:F[X]) (n:ℕ):oI (p^n)=(oI p)^n:=by
 rw[oI,Polynomial.map_pow,taylor_pow];rfl

theorem HXE {h:F[X]} (add:BBq h):oI h=h.map C+C h:=by
 let φ:F→+*F[X][X]:=C.comp C
 have hh:=add _ φ Polynomial.X (C Polynomial.X)
 have hx:h.eval₂ φ Polynomial.X=h.map C:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_C_X]
 have hy:h.eval₂ φ (C Polynomial.X)=C h:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_at_apply,eval_map,eval₂_C_X]
 rw[hx,hy,eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],eval_map] at hh
 exact hh

theorem LWW {R:Type} [CommRing R] (u v:R[X]):
    (u*v).coeff 1=u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>u.coeff i*v.coeff j) 1]
 simp [Finset.sum_range_succ]

theorem HUm {h:F[X]} (add:BBq h):h.coeff 0=0:=by
 have t:=congrArg (fun p:F[X][X]=>p.coeff 0) (HXE add)
 simp only[DaE,coeff_add,coeff_map,coeff_C_zero] at t
 exact C_injective (add_right_cancel (t.symm.trans (zero_add _).symm) |>.trans (map_zero C).symm)

def Bkg (J e B:F[X]):F[X][X]:=(C e*oI J-C J*oI e)*oI B

theorem EWa (J e B:F[X]):
    (Bkg J e B).coeff 1=(J*e).derivative*B:=by
 rw[Bkg,LWW,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   DaE,DaE,DaE,Dml J,Dml e,hasseDeriv_one,derivative_mul]
 linear_combination -(J*e.derivative*B)*CharTwo.two_eq_zero (R:=F[X])

theorem FFk (l A:F[X]) (l0:l.coeff 0=0):
    (line l A).coeff 1=C (l.coeff 1)*A:=by
 rw[line,LWW,coeff_map,coeff_map,l0,map_zero,zero_mul,zero_add,DaE]

def Small (p:F[X][X]) (n:ℕ):Prop:=∀ i,(p.coeff i).natDegree≤n

theorem Small.jetS (p:F[X]):Small (oI p) p.natDegree:=by
 intro i
 rw[Dml]
 exact (natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _)

theorem Small.row (p:F[X]):Small (p.map C) 0:=by
 intro i;rw[coeff_map,natDegree_C]

theorem Small.fixed (p:F[X]):Small (C p) p.natDegree:=by
 intro i;rw[coeff_C];split<;>simp

theorem Small.mul {p q:F[X][X]} {a b:ℕ} (h:Small p a) (k:Small q b):Small (p*q) (a+b):=by
 intro i
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact natDegree_mul_le.trans (Nat.add_le_add (h _) (k _))

theorem Small.plus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
    (ha:a≤c) (hb:b≤c):Small (p+q) c:=by
 intro i
 rw[coeff_add]
 exact (natDegree_add_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))

theorem Small.minus {p q:F[X][X]} {a b c:ℕ} (h:Small p a) (k:Small q b)
    (ha:a≤c) (hb:b≤c):Small (p-q) c:=by
 intro i
 rw[coeff_sub]
 exact (natDegree_sub_le _ _).trans (max_le ((h _).trans ha) ((k _).trans hb))

theorem Mtv (J e B h p:F[X]) (eq:J=h*e+p) (add:BBq h):
    Small (Bkg J e B) (e.natDegree+max e.natDegree p.natDegree+B.natDegree):=by
 have quot:C e*oI J-C J*oI e=
    (C e*h.map C*oI e+C e*oI p) -C p*oI e:=by
  rw[eq,HXD,EXh,HXE add,map_add,map_mul];ring
 rw[Bkg,quot]
 apply Small.mul _ (Small.jetS B)
 apply Small.minus _ ((Small.fixed p).mul (Small.jetS e)) le_rfl (by omega)
 exact (((Small.fixed e).mul (Small.row h)).mul (Small.jetS e)).plus
  ((Small.fixed e).mul (Small.jetS p)) (by omega) (by omega)

theorem SNu (l A:F[X]):Small (line l A) A.natDegree:=by
 simpa [line] using (Small.row l).mul (Small.jetS A)

theorem HS1 (p:F[X]):
    ∃ q:F[X][X],oI (p^32)=C (p^32)+Polynomial.X^32*q:=by
 have dv:Polynomial.X∣oI p -C p:=by rw[X_dvd_iff,coeff_sub,DaE,coeff_C_zero,sub_self]
 obtain ⟨q,eq⟩:=dv
 refine ⟨q^32,?_⟩
 rw[LRp,sub_eq_iff_eq_add.mp eq,show (32:ℕ)=2^5 by decide,
    add_pow_char_pow _ _ 2,mul_pow,map_pow,add_comm]

theorem LIp (e p U l:F[X]) (uu:U=l*e^32+p^32) (add:BBq l):
    ∃ q:F[X][X],oI U=C U+l.map C*C (e^32)+Polynomial.X^32*q:=by
 obtain ⟨a,ha⟩:=HS1 e
 obtain ⟨b,hb⟩:=HS1 p
 refine ⟨oI l*a+b,?_⟩
 rw[uu,HXD,EXh,ha,hb,HXE add,map_add,map_mul];ring

theorem residue (e J U l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:BBq l) (i:ℕ) (hi:i<32):
    G∣(Bkg J e B).coeff i -e^33*(line l A).coeff i:=by
 obtain ⟨q,eq⟩:=LIp e p U l uu add
 have step:oI J*oI B=oI U*oI A:=by rw[gg,jj,EXh,EXh];ring
 let t:=C e*C B*oI A -C A*oI e*oI B
 have mod:Bkg J e B-C (e^33)*line l A=
     C G*t+Polynomial.X^32*(C e*q*oI A):=by
  unfold t Bkg line
  rw[sub_mul,mul_assoc (C e),step,eq,gg,jj,map_mul,map_mul,map_pow,map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) mod
 simp only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt hi),add_zero] at h
 exact ⟨_,h⟩

theorem Sxg (G v w:F[X]) (gn:G≠0) (dv:G∣v-w)
    (le:v.natDegree<G.natDegree) (lt:w.natDegree<G.natDegree):v=w:=by
 apply sub_eq_zero.mp
 by_contra h
 have ge:=natDegree_le_of_dvd dv h
 exact (not_le.mpr ((natDegree_sub_le _ _).trans_lt (max_lt le lt))) ge

private theorem K3 (J e U h l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:BBq l) (eq:J=h*e+p) (high:BBq h)
    (gn:G≠0) (an:A≠0) (ab:IsCoprime A B) (wn:(J*e).derivative≠0) (l1:l.coeff 1≠0)
    (cost:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree):
    ∀ i:ℕ,i<32→
    (Bkg J e B).coeff i*(line l A).coeff 1=(Bkg J e B).coeff 1*(line l A).coeff i:=by
 intro i hi
 let R:=Bkg J e B
 let L:=line l A
 have res (k:ℕ) (hk:k<32):G∣R.coeff k-e^33*L.coeff k:=residue e J U l p G A B jj gg uu add k hk
 have dv:G∣R.coeff i*L.coeff 1 -R.coeff 1*L.coeff i:=by
  have t:=dvd_sub (dvd_mul_of_dvd_left (res i (by omega)) (L.coeff 1))
    (dvd_mul_of_dvd_left (res 1 (by decide)) (L.coeff i))
  convert t using 1
  ring
 have top (k m:ℕ):(R.coeff k*L.coeff m).natDegree<G.natDegree:=
  natDegree_mul_le.trans_lt ((Nat.add_le_add (Mtv J e B h p eq high k) (SNu l A m)).trans_lt cost)
 exact Sxg _ _ _ gn dv (top i 1) (top 1 i)
theorem common (J e U h l p G A B:F[X]) (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:BBq l) (eq:J=h*e+p) (high:BBq h)
    (gn:G≠0) (an:A≠0) (ab:IsCoprime A B) (wn:(J*e).derivative≠0) (l1:l.coeff 1≠0)
    (cost:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree):
    30*A.natDegree≤31*(J*e).derivative.natDegree:=by
 have l0:=HUm add
 refine charge l A (J*e) an wn (dvd_mul_of_dvd_left (by rw[jj];exact dvd_mul_left _ _) _) l0 l1 ?_
 intro i hi
 have ex:=K3 J e U h l p G A B jj gg uu add eq high gn an ab wn l1 cost i (by omega)
 rw[FFk l A l0,EWa] at ex
 apply ab.dvd_of_dvd_mul_left
 rw[←mul_assoc,mul_comm B,←ex]
 exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem M8u (J U:F[X]) (jn:J≠0):
    ∃ G A B m n:F[X],G≠0∧J=G*A∧U=G*B∧IsCoprime A B∧G=J*m+U*n:=by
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

set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
/--The first 31 LGw Taylor coefficients Adi. -/
private def K2 (p:F[X]):Prop:=
 ∀ i:ℕ,0< i→i<32→(oI p).coeff i=0
private theorem LL (F:Type) [Field F] [CharP F 2] (d:ℕ):
    (d.choose (d%32):F)=1:=by
 let x0:F[X]:=Polynomial.X
 have ht:(x0+1)^32=x0^32+1:=by
  rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,one_pow]
 have dv:x0^32∣(x0+1)^(32*(d/32))-1:=by
  rw[pow_mul,ht]
  have sq:=sub_dvd_pow_sub_pow (x0^32+1) 1 (d/32)
  simpa using sq
 obtain ⟨r,hr⟩:=dv
 have eq:(x0+1)^d=(x0+1)^(d%32)+x0^32*(r*(x0+1)^(d%32)):=by
  calc
   _=(x0+1)^(32*(d/32)+d%32):=by rw[Nat.div_add_mod _ _]
   _=(x0+1)^(32*(d/32))*(x0+1)^(d%32):=pow_add _ _ _
   _=_:=by rw[sub_eq_iff_eq_add.mp hr];ring
 have ex:=congrArg (fun p:F[X]=>p.coeff (d%32)) eq
 dsimp only[x0] at ex
 rw[coeff_X_add_one_pow,coeff_add,coeff_X_add_one_pow,Nat.choose_self,Nat.cast_one,
    coeff_X_pow_mul',if_neg (by omega),add_zero] at ex
 exact ex
private theorem K2.mod32 {p:F[X]} (h:K2 p):p.natDegree%32=0:=by
 by_contra ne
 have hz:=h (p.natDegree%32) (by omega) (by omega)
 rw[Dml] at hz
 have eq:=congrArg (fun q:F[X]=>q.coeff (p.natDegree-p.natDegree%32)) hz
 rw[hasseDeriv_coeff,show p.natDegree-p.natDegree%32+p.natDegree%32=p.natDegree by omega,
    LL,one_mul,coeff_zero] at eq
 have hpn:p≠0:=by intro z;rw[z,natDegree_zero] at ne;contradiction
 exact leadingCoeff_ne_zero.mpr hpn eq
private theorem K2.mul {p q:F[X]} (hp:K2 p) (hq:K2 q):K2 (p*q):=by
 intro i hi lt
 rw[EXh,coeff_mul]
 apply Finset.sum_eq_zero
 rintro ⟨j,k⟩ hjk
 have eq:j+k=i:=Finset.mem_antidiagonal.mp hjk
 change (oI p).coeff j*(oI q).coeff k=0
 rcases eq_zero_or_pos j with h|h
 ·rw[hq k (by omega) (by omega),mul_zero]
 rw[hp j h (by omega),zero_mul]
private theorem K2.add {p q:F[X]} (hp:K2 p) (hq:K2 q):K2 (p+q):=by
 intro i hi lt
 rw[HXD,coeff_add,hp i hi lt,hq i hi lt,add_zero]
private theorem K6 (p:F[X]):K2 (p^32):=by
 intro i hi lt
 obtain ⟨q,hq⟩:=HS1 p
 rw[hq,coeff_add,coeff_X_pow_mul',if_neg (by omega),coeff_C,if_neg (by omega),add_zero]
private theorem K5 {A T:F[X]} (WU:IsCoprime A T)
    (rel:∀ i:ℕ,0< i→i<32→T*(oI A).coeff i=A*(oI T).coeff i):
    K2 A:=by
 intro i lo hi
 by_cases h:A.natDegree< i
 ·rw[Dml,hasseDeriv_eq_zero_of_lt_natDegree A i h]
 have d:A∣(oI A).coeff i:=WU.dvd_of_dvd_mul_left (by rw[rel i lo hi];exact dvd_mul_right _ _)
 by_contra n
 have g:=natDegree_le_of_dvd d n
 rw[Dml] at g
 have u:=natDegree_hasseDeriv_le A i
 omega
private theorem K4 {e J U l p G A B:F[X]} (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:BBq l) (gn:G≠0) (i:ℕ) (hi:i<32)
    :(Bkg J e B).coeff i-e^33*(line l A).coeff i=G*(Bkg A (e*B) 1).coeff i:=by
 obtain ⟨q,eq⟩:=LIp e p U l uu add
 have step:oI J*oI B=oI U*oI A:=by rw[gg,jj,EXh,EXh];ring
 let t:=C (e*B)*oI A-C A*oI (e*B)
 have ht:Bkg J e B-C (e^33)*line l A=
     C G*t+Polynomial.X^32*(C e*q*oI A):=by
  unfold t Bkg line
  rw[sub_mul,mul_assoc (C e),step,eq,gg,jj,map_mul,map_mul,map_mul,EXh]
  simp only[map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) ht
 have th:t=Bkg A (e*B) 1:=by simp[Bkg,oI,t]
 rw[th] at h
 simpa only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt hi),add_zero] using h
private theorem L5 {e J U l p G A B:F[X]} (jj:J=G*A) (gg:U=G*B)
    (uu:U=l*e^32+p^32) (add:BBq l) (gn:G≠0) (i:ℕ) (hi:i<32)
    (ex:(Bkg J e B).coeff i=e^33*(line l A).coeff i):
    (e*B)*(oI A).coeff i=A*(oI (e*B)).coeff i:=by
 have h:=K4 jj gg uu add gn i hi
 rw[ex,sub_self] at h
 have hz:=(mul_eq_zero.mp h.symm).resolve_left gn
 simp only[Bkg,show oI (1:F[X])=1 by simp[oI],mul_one,coeff_sub,coeff_C_mul] at hz
 exact sub_eq_zero.mp hz

private theorem K8 {h:F[X]} (add:BBq h):h.derivative.natDegree=0:=by
 have hh:=congrArg (fun t:F[X][X]=>t.coeff 1) (HXE add)
 simp only[Dml,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at hh
 rw[hh,natDegree_C]
private theorem L6 (J e h p:F[X]) (eq:J=h*e+p) (high:BBq h) (lt:e.natDegree<p.natDegree):
 (J*e).derivative.natDegree<e.natDegree+p.natDegree:=by
 have wd:(J*e).derivative=h.derivative*e^2+(p*e).derivative:=by
  rw[eq,add_mul,mul_assoc,←pow_two,derivative_add,derivative_mul,derivative_pow]
  simp[CharTwo.two_eq_zero]
 rw[wd]
 refine natDegree_add_le _ _ |>.trans_lt (max_lt ?_ ?_)
 ·apply natDegree_mul_le.trans_lt
  rw[K8 high,natDegree_pow];omega
 have dd:=natDegree_mul_le (p:=p) (q:=e)
 by_cases h0:(p*e).natDegree=0
 ·rw[derivative_of_natDegree_zero h0,natDegree_zero];omega
 have de:=natDegree_derivative_lt h0
 omega

private theorem LC {S:Source F} {h l p G A B:F[X]} (f:Frame S 32 65536 h l p)
 (l1:l.coeff 1≠0) (jj:S.J=G*A) (gg:S.U=G*B)
 (ab:IsCoprime A B) (gn:G≠0) (an:A≠0) (bn:B≠0) (wn:(S.J*S.e).derivative≠0)
 (cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
 (hi:S.U.natDegree+S.e.natDegree≤65350)
 (ch:30*A.natDegree≤31*(S.J*S.e).derivative.natDegree)
 (wd:(S.J*S.e).derivative.natDegree≤S.e.natDegree+max S.e.natDegree p.natDegree):
 ∀ i:ℕ,i<32→(Bkg S.J S.e B).coeff i=S.e^33*(line l A).coeff i:=by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have cr:=K3 _ _ _ _ _ _ _ _ _ jj gg uu f.low f.ej f.high gn an ab wn l1 cost
 have rs:=K4 jj gg uu f.low gn
 have l0:=HUm f.low
 have tc (i:ℕ) (hi:i<32):
   (Bkg A (S.e*B) 1).coeff i*(line l A).coeff 1=
   (Bkg A (S.e*B) 1).coeff 1*(line l A).coeff i:=by
  apply mul_left_cancel₀ gn
  rw[←mul_assoc,←mul_assoc,←rs i hi,←rs 1 (by decide),sub_mul,sub_mul,cr i hi]
  ring
 have tz:(A*(S.e*B)).derivative=0:=by
  by_contra nz
  have c:=charge l A (A*(S.e*B)) an nz (dvd_mul_right _ _) l0 l1 (by
   intro i lt
   have t:=tc i (by omega)
   rw[FFk _ _ l0,EWa,mul_one] at t
   rw[←t,mul_comm _ (C _*A)]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d:=rs 1 (by decide)
  rw[EWa,EWa,mul_one,FFk _ _ l0] at d
  have sd:=natDegree_sub_le ((S.J*S.e).derivative*B) (S.e^33*(C (l.coeff 1)*A))
  rw[d,natDegree_mul gn nz] at sd
  have le:=natDegree_mul_le (p:=(S.J*S.e).derivative) (q:=B)
  have ce:=natDegree_mul_le (p:=S.e^33) (q:=C (l.coeff 1)*A)
  rw[natDegree_pow] at ce
  have cc:=natDegree_mul_le (p:=C (l.coeff 1)) (q:=A)
  rw[natDegree_C] at cc
  have lt:S.e.natDegree<p.natDegree:=by omega
  have dp:=L6 _ _ _ _ f.ej f.high lt
  have bo:S.e.natDegree≤1917:=by
   by_contra! h
   have pm:p.natDegree≤1982:=by omega
   omega
  by_cases hi:S.e.natDegree<1900
  ·omega
  have pm:p.natDegree≤1982:=by omega
  omega
 intro i lt
 have t:=tc i lt
 rw[EWa,tz,zero_mul,zero_mul,FFk _ _ l0] at t
 have eq:=(mul_eq_zero.mp t).resolve_right (mul_ne_zero (C_ne_zero.mpr l1) an)
 have d:=rs i lt
 rw[eq,mul_zero] at d
 exact sub_eq_zero.mp d

private theorem K7 (b c:F[X]):
 (oI (b^32*c)).coeff 32=b^32*(oI c).coeff 32+(b.derivative)^32*c:=by
 obtain ⟨q,hq⟩:=HS1 b
 have co:(oI (b^32)).coeff 32=(b.derivative)^32:=by
  have hh:(oI b^(2^5)).coeff (1*2^5)=(oI b).coeff 1^(2^5):=by
   rw[←map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),iterateFrobenius_def]
  rw[LRp]
  rw[Dml,hasseDeriv_one] at hh
  exact hh
 rw[hq,coeff_add,coeff_X_pow_mul',coeff_C,if_neg (by decide),if_pos le_rfl,Nat.sub_self,zero_add] at co
 rw[EXh,hq,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
  coeff_mul]
 simp [co,DaE]

private theorem L7 {H h e p J A B:F[X]} (high:BBq h) (ej:J=h*e+p)
 (dh:H.derivative.natDegree=0) (ee:e.natDegree=0) (db:B.natDegree=0) (an:A≠0)
 (en:e≠0) (pd:p.natDegree=2016) (da:A.natDegree=1024)
 (wd:(J*e).derivative.natDegree=1024)
 (sm:(H^32*(e*B)+p^32*A).natDegree=2016):False:=by
 have dp:p.derivative.natDegree=1024:=by
  have de:e.derivative=0:=derivative_of_natDegree_zero ee
  rw[ej,derivative_mul,de,mul_zero,add_zero,derivative_add,derivative_mul,
    de,mul_zero,add_zero] at wd
  have Lg:h.derivative*e+p.derivative≠0:=by intro z;rw[z,zero_mul,natDegree_zero] at wd;omega
  rw[natDegree_mul Lg en,ee,add_zero] at wd
  have dx:=natDegree_mul_le (p:=h.derivative) (q:=e)
  rw[K8 high,ee] at dx
  have ne:(h.derivative*e).natDegree≠p.derivative.natDegree:=by
   have g:=natDegree_add_le (h.derivative*e) (p.derivative)
   omega
  rw[A73.CXH ne] at wd
  omega
 have eb:(e*B).natDegree=0:=by have:=natDegree_mul_le (p:=e) (q:=B);omega
 have zb:(oI (e*B)).coeff 32=0:=by rw[Dml,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)]
 have bd:=Small.jetS (H^32*(e*B)+p^32*A) 32
 rw[sm,HXD,coeff_add,K7,K7,zb,mul_zero,zero_add] at bd
 have h0:((H.derivative)^32*(e*B)).natDegree=0:=by
  have le:=natDegree_mul_le (p:=H.derivative^32) (q:=e*B)
  rw[natDegree_pow,dh,eb] at le
  omega
 have h1:((p.derivative)^32*A).natDegree=33792:=by
  have pn:p.derivative≠0:=by intro z;rw[z,natDegree_zero] at dp;omega
  rw[natDegree_mul (pow_ne_zero _ pn) an,natDegree_pow,dp,da]
 have h2:(p^32*(oI A).coeff 32).natDegree=0∨64512≤(p^32*(oI A).coeff 32).natDegree:=by
  by_cases z:(oI A).coeff 32=0
  ·left;rw[z,mul_zero,natDegree_zero]
  have pn:p≠0:=by intro n;rw[n,natDegree_zero] at pd;omega
  right
  rw[natDegree_mul (pow_ne_zero _ pn) z,natDegree_pow,pd]
  omega
 have h3:=A73.CXH (p:=p^32*(oI A).coeff 32) (q:=p.derivative^32*A) (by omega)
 rw[A73.CXH (by omega),h3] at bd
 omega


private theorem K9 {S:Source F} {h l p G A B:F[X]} (f:Frame S 32 65536 h l p)
    (l1:l.coeff 1≠0) (dl:l.natDegree=16) (hs:∃y H:F[X],h=y+H^32∧y.natDegree=16∧H.derivative.natDegree=0)
    (jj:S.J=G*A) (gg:S.U=G*B) (ab:IsCoprime A B) (gn:G≠0) (an:A≠0) (bn:B≠0)
    (wn:(S.J*S.e).derivative≠0)
    (cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
    (hi:S.U.natDegree+S.e.natDegree≤65350)
    (ch:30*A.natDegree≤31*(S.J*S.e).derivative.natDegree)
    (wd:(S.J*S.e).derivative.natDegree≤S.e.natDegree+max S.e.natDegree p.natDegree):False:=by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have ex:=LC f l1 jj gg ab gn an bn wn cost hi ch wd
 have ex1:=ex 1 (by decide)
 rw[EWa,FFk _ _ (HUm f.low)] at ex1
 have WU:IsCoprime B S.e:=
  (f.AsZ.of_isCoprime_of_dvd_left (show B∣S.U by rw[gg];exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
    (by rw[f.len];exact dvd_pow_self _ (by decide))
 have dv:B∣C (l.coeff 1):=by
  apply ab.symm.dvd_of_dvd_mul_right
  apply (show IsCoprime B (S.e^33) from WU.pow_right).dvd_of_dvd_mul_left
  rw[←ex1]
  exact dvd_mul_left _ _
 have cn:C (l.coeff 1)≠0:=C_ne_zero.mpr l1
 have db:B.natDegree=0:=by
  have g:=natDegree_le_of_dvd dv cn
  rw[natDegree_C] at g
  omega
 have ac:IsCoprime A (S.e*B):=
   (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right ab
 have rel (i:ℕ) (hi:i<32):=L5 jj gg uu f.low gn i hi (ex i hi)
 have sa:=K5 ac (fun i _ hi=>rel i hi)
 have st:=K5 ac.symm (fun i _ hi=>(rel i hi).symm)
 have ma:=sa.mod32
 have mt:=st.mod32
 rw[natDegree_mul f.en bn] at mt
 have sep:=congrArg natDegree ex1
 rw[natDegree_mul wn bn,natDegree_mul (pow_ne_zero _ f.en) (mul_ne_zero cn an),natDegree_pow,natDegree_mul cn an,natDegree_C,db] at sep
 have ey:S.e.natDegree=0∨S.e.natDegree=32:=by omega
 obtain ⟨y,H,hh,dy,dh⟩:=hs
 have r:=((K6 H).mul st).add ((K6 p).mul sa)
 have md:=r.mod32
 have je:(y+H^32)*S.e*B+p*B=l*S.e^32*A+p^32*A:=by
  have t:S.J*B=S.U*A:=by rw[jj,gg];ring
  rw[f.ej,hh,uu,add_mul,add_mul _ _ A] at t
  exact t
 have de:H^32*(S.e*B)+p^32*A=p*B+(l*(S.e^32*A)+y*(S.e*B)):=by
  linear_combination je+(p^32*A-p*B-y*(S.e*B))*CharTwo.two_eq_zero (R:=F[X])
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at top;omega
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at dl;omega
 have yn:y≠0:=by intro z;rw[z,natDegree_zero] at dy;omega
 have lp:(l*(S.e^32*A)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[natDegree_mul ln (mul_ne_zero (pow_ne_zero _ f.en) an),natDegree_mul (pow_ne_zero _ f.en) an,
   natDegree_pow,dl];omega
 have yp:(y*(S.e*B)).natDegree=16+S.e.natDegree:=by
  rw[natDegree_mul yn (mul_ne_zero f.en bn),natDegree_mul f.en bn,db,dy];omega
 have d0:(l*(S.e^32*A)+y*(S.e*B)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[A73.CXH (by omega),lp,yp];omega
 have d1:(p*B).natDegree=p.natDegree:=by rw[natDegree_mul pn bn,db,add_zero]
 have d2:(H^32*(S.e*B)+p^32*A).natDegree=max p.natDegree (16+32*S.e.natDegree+A.natDegree):=by
  rw[de,A73.CXH (by omega),d1,d0]
 rw[d2] at md
 have ee:S.e.natDegree=0:=by omega
 exact L7 f.high f.ej dh ee db an f.en (by omega) (by omega) (by omega) (by omega)

theorem RtF {S:Source F} {h l p:F[X]} (f:Frame S 32 65536 h l p)
    (wn:(S.J*S.e).derivative≠0) (l1:l.coeff 1≠0)
    (dl:l.natDegree=16) (hs:∃y H:F[X],h=y+H^32∧y.natDegree=16∧H.derivative.natDegree=0)
    (hi:S.U.natDegree+S.e.natDegree≤65350):Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 obtain ⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=M8u S.J S.U f.jn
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
  have wd:=Mtv S.J S.e 1 h p f.ej f.high 1
  rw[EWa,mul_one,natDegree_one,add_zero] at wd
  exact K9 f l1 dl hs jj gg ab gn an bn wn cost hi ch wd
 intro R _ _ σ x y nil hj hu _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[hj,hu,zero_mul,zero_mul,add_zero]

private theorem L9 {K:Type} [Field K] (ι:F→+*K) (x:K)
 {A U l:F[X]} (an:A≠0) (WU:IsCoprime A U)
 (l0:l.coeff 0=0) (l1:l.coeff 1≠0)
 (tc:∀i:ℕ,i<32→(Bkg A U 1).coeff i*(line l A).coeff 1=
    (Bkg A U 1).coeff 1*(line l A).coeff i):
 (A.map ι).rootMultiplicity x=0∨31≤(A.map ι).rootMultiplicity x:=by
 let d:=(A.map ι).rootMultiplicity x
 by_cases dz:d=0
 ·exact Or.inl dz
 right
 change 31≤d
 by_contra! sm
 have ax:(A.map ι).eval x=0:=(rootMultiplicity_pos (Polynomial.map_ne_zero an)).mp (Nat.pos_of_ne_zero dz)
 have ux:(U.map ι).eval x≠0:=by
  intro z
  obtain ⟨r,s,h⟩:=WU.map (Polynomial.mapRingHom ι)
  have eq:=congrArg (eval x) h
  change (r*A.map ι+s*U.map ι).eval x=(1:K[X]).eval x at eq
  simp only[eval_add,eval_mul,ax,z,mul_zero,add_zero,eval_one] at eq
  exact zero_ne_one eq
 have c1:(l.map ι).coeff 1≠0:=by rw[coeff_map];exact (map_ne_zero_iff ι ι.injective).mpr l1
 have ln:l.map ι≠0:=by intro z;rw[z,coeff_zero] at c1;contradiction
 have ld:(l.map ι).natTrailingDegree=1:=by
  have p:=natTrailingDegree_le_of_ne_zero c1
  have q:=natTrailingDegree_ne_zero.mpr ⟨ln,by rw[coeff_map,l0,map_zero]⟩
  omega
 have tn:taylor x (A.map ι)≠0:=fun e=>Polynomial.map_ne_zero (f:=ι) an ((taylor_eq_zero _ _).mp e)
 have td:(taylor x (A.map ι)).natTrailingDegree=d:=by
  rw[taylor_apply];exact (rootMultiplicity_eq_natTrailingDegree).symm
 have Adi:(((line l A).coeff d).map ι).eval x=0:=by
  rw[LIt]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  rw[natTrailingDegree_mul ln tn,ld,td];omega
 have LP:(((oI A).coeff d).map ι).eval x≠0:=by
  rw[Dml,←hasseDeriv_map,←taylor_coeff,←td]
  exact coeff_natTrailingDegree_ne_zero.mpr tn
 have LI:(((Bkg A U 1).coeff d).map ι).eval x≠0:=by
  have one:oI (1:F[X])=1:=by simp[oI]
  rw[Bkg,one,mul_one,coeff_sub,coeff_C_mul,coeff_C_mul,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_mul,eval_sub,eval_mul,eval_mul,ax,zero_mul,sub_zero]
  exact mul_ne_zero ux LP
 have det:(Bkg A U 1).coeff d*(line l A).coeff (1+d)=
       (Bkg A U 1).coeff (1+d)*(line l A).coeff d:=by
  apply mul_right_cancel₀ (show (line l A).coeff 1≠0 by rw[FFk _ _ l0];exact mul_ne_zero (C_ne_zero.mpr l1) an)
  rw[mul_right_comm,tc _ (by omega),mul_right_comm ((Bkg A U 1).coeff (1+d)) ((line l A).coeff d),tc (1+d) (by omega)]
  ring
 have ev:=congrArg (fun p:F[X]=>(p.map ι).eval x) det
 simp only[Polynomial.map_mul,eval_mul,Adi,mul_zero] at ev
 exact mul_ne_zero LI (FnQ ι x l A an l0 l1) ev
private theorem Kj {K:Type} [Field K] [CharP K 2] (ι:F→+*K) (x:K)
 {A B J E l:F[X]} (bn:B≠0) (ax:(A.map ι).eval x≠0)
 (l0:l.coeff 0=0) (l1:l.coeff 1≠0)
 (tc:(Bkg J E B).coeff 2*(line l A).coeff 1=(Bkg J E B).coeff 1*(line l A).coeff 2)
 (bx:(B.map ι).rootMultiplicity x=1)
 (wn:((J*E).derivative.map ι)≠0):
 2≤((J*E).derivative.map ι).rootMultiplicity x:=by
 have b0:(B.map ι).eval x=0:=(rootMultiplicity_pos (Polynomial.map_ne_zero bn)).mp (by omega)
 have b1:(B.map ι).derivative.eval x≠0:=by
  intro z
  have m:=(one_lt_rootMultiplicity_iff_isRoot (Polynomial.map_ne_zero bn)).mpr ⟨b0,z⟩
  omega
 let v:=C E*oI J-C J*oI E
 have v0:v.coeff 0=0:=by rw[show v=C E*oI J-C J*oI E from rfl,coeff_sub,coeff_C_mul,coeff_C_mul,DaE,DaE,mul_comm,sub_self]
 have v1:v.coeff 1=(J*E).derivative:=by
  have one:oI (1:F[X])=1:=by simp[oI]
  have q:=EWa J E 1
  rw[Bkg,one,mul_one,mul_one] at q
  exact q
 have cq:(Bkg J E B).coeff 2=v.coeff 2*B+(J*E).derivative*B.derivative:=by
  have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
  change (v*oI B).coeff 2=_
  rw[coeff_mul,h]
  simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
   Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,v0,zero_mul,zero_add,
   DaE,Dml _ 1,hasseDeriv_one,v1]
  ring
 rw[cq,EWa,FFk _ _ l0] at tc
 have ev:=congrArg (fun p:F[X]=>(p.map ι).eval x) tc
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_add,eval_C,
  b0,mul_zero,zero_add,zero_mul,←derivative_map] at ev
 have cn:ι (l.coeff 1)≠0:=(map_ne_zero_iff ι ι.injective).mpr l1
 have wx:=(mul_eq_zero.mp ((mul_eq_zero.mp ev).resolve_right (mul_ne_zero cn ax))).resolve_right b1
 apply (one_lt_rootMultiplicity_iff_isRoot wn).mpr
 rw[←Polynomial.map_mul,derivative_map] at wx
 refine ⟨wx,?_⟩
 rw[←derivative_map]
 have dv:((J*E).map ι).derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero]
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  ·have h:((n+1+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]
  ·have h:((n+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]
 rw[dv];exact eval_zero

private theorem L8 {K:Type} [Field K] [CharP K 2] (ι:F→+*K)
 {S:Source F} {h l p:F[X]} (f:Frame S 32 65536 h l p)
 (wn:(S.J*S.e).derivative≠0) (l1:l.coeff 1≠0):
 (∀x:K,(S.U.map ι).rootMultiplicity x≤1→
   ((S.J.map ι).rootMultiplicity x≤1∨31≤(S.J.map ι).rootMultiplicity x)∧
   ((S.J.map ι).rootMultiplicity x=1→(S.U.map ι).rootMultiplicity x=1)∧
    ((S.J.map ι).rootMultiplicity x=0→(S.U.map ι).rootMultiplicity x=1→
     2≤((S.J*S.e).derivative.map ι).rootMultiplicity x))∨
 Cut S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 obtain ⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=M8u S.J S.U f.jn
 have an:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have bn:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn bn]
 have jd:=f.jd
 rw[jj,natDegree_mul gn an] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 by_cases sm:G.natDegree≤(2097152+33*S.U.natDegree+96*S.e.natDegree)/96
 ·right
  refine ⟨1,by decide,G,gn,by omega,?_⟩
  intro R _ _ σ x y nil hj hu _
  rw[pow_one] at nil
  rw[nil,add_zero,bez,map_add,map_mul,map_mul]
  change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
  rw[hj,hu,zero_mul,zero_mul,add_zero]
 left
 have cost:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
 have uu:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have cr:=K3 _ _ _ _ _ _ _ _ _ jj gg uu f.low f.ej f.high gn an ab wn l1 cost
 have rs:=K4 jj gg uu f.low gn
 have l0:=HUm f.low
 have tc (i:ℕ) (hi:i<32):
   (Bkg A (S.e*B) 1).coeff i*(line l A).coeff 1=
   (Bkg A (S.e*B) 1).coeff 1*(line l A).coeff i:=by
  apply mul_left_cancel₀ gn
  rw[←mul_assoc,←mul_assoc,←rs i hi,←rs 1 (by decide),sub_mul,sub_mul,cr i hi]
  ring
 have ac:IsCoprime A (S.e*B):=
   (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right ab
 intro x hi
 have ga:=L9 ι x an ac l0 l1 tc
 have nu:=congrArg (fun p:F[X]=>(p.map ι).rootMultiplicity x) gg
 have nj:=congrArg (fun p:F[X]=>(p.map ι).rootMultiplicity x) jj
 simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (Polynomial.map_ne_zero (f:=ι) gn)
   (Polynomial.map_ne_zero bn))] at nu
 simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (Polynomial.map_ne_zero (f:=ι) gn)
   (Polynomial.map_ne_zero an))] at nj
 refine ⟨by omega,by omega,?_⟩
 intro j0 u1
 have ax:(A.map ι).eval x≠0:=by
  intro z
  have:=(rootMultiplicity_pos (Polynomial.map_ne_zero an)).mpr (show (A.map ι).IsRoot x from z)
  omega
 exact Kj ι x bn ax l0 l1 (cr 2 (by decide)) (by omega) (Polynomial.map_ne_zero wn)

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
attribute [local irreducible] LY
variable {D:Mt} {s:Ra D} {p q:K[X]} {R T:E}
private theorem LR (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^j)) (ed:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (ON:Finset L)
  (lo hi:List BF64) (D0:ℕ) (hD:2^j*D0=524288)
  (ld:(linear emb lo).natDegree=2^(j+1))
  (split:LY=linear emb lo+(linear emb hi)^(2^(j+2))):
  let U:=ACN (C A.eta) B.num B.den
  ∃ (S:Source K) (a:K[X]),
   Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a∧
   S.J=J∧S.e=e∧S.U=C (A.gamma^4)*U∧
   S.U.natDegree=U.natDegree∧B.den.natDegree=2^j*S.e.natDegree∧
   ∀ M:ℕ,Witness S M→AM7 (A.WT B) U ON≤(M:ℤ):=by
 intro U
 let a:=J+linear emb hi*e
 let g:=A.gamma^4
 let V:=C g*U
 let S:Source K:=⟨e,J,V,2^(j+2)⟩
 have ys:U.Separable:=uic (c:=C A.eta) B.coprime
 have gn:g≠0:=pow_ne_zero _ A.AoP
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
 have loc:V=LY*e^(2^(j+2))+J^(2^(j+2)):=by
  have loc:LY*B.den ^ 4=(C A.gamma)^4*U+(A.WT B)^4:=B.A1h
  rw[gd,ed,← pow_mul,← pow_mul,show (2:ℕ)^j*4=2^(j+2) by rw[pow_add];rfl] at loc
  unfold V g
  rw[map_pow]
  linear_combination -loc-J ^ (2 ^ (j+2))*CharTwo.two_eq_zero (R:=K[X])
 have AsZ:IsCoprime V (e^(2^(j+2))):=by
  have r:IsCoprime (J^(2^(j+2))) (e^(2^(j+2))):=red.pow
  obtain ⟨u,v,eq⟩:=r
  refine ⟨u,v-u*LY,?_⟩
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
  change (ACN (C A.eta) B.num B.den).natDegree=_
  rw[dx,de,show (2:ℕ)^(j+2)=2^j*4 by rw[pow_add];rfl,
   show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
   Nat.add_comm]
 have frame:Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a:=
  ⟨rfl,⟨j+2,rfl⟩,jn,en,un,red,AsZ,add_linear _ _,add_linear _ _,ej,eu,jd,du⟩
 refine ⟨S,a,frame,rfl,rfl,rfl,vd,de,?_⟩
 intro M hm
 rw[gd]
 exact frame.bound j U ys g rfl hm ON
theorem SNU (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.WT B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (wn:(J*e).derivative≠0) (ON:Finset L):
  let U:=ACN (C A.eta) B.num B.den
  (8*65351≤8*U.natDegree+B.den.natDegree∧
   ∀x:L,((J.map (algebraMap K L)).rootMultiplicity x≤1∨31≤(J.map (algebraMap K L)).rootMultiplicity x)∧
    ((J.map (algebraMap K L)).rootMultiplicity x=1→(U.map (algebraMap K L)).rootMultiplicity x=1)∧
    ((J.map (algebraMap K L)).rootMultiplicity x=0→(U.map (algebraMap K L)).rootMultiplicity x=1→
     2≤((J*e).derivative.map (algebraMap K L)).rootMultiplicity x))∨
  96*AM7 (A.WT B) U ON≤2097152+33*(U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,sj,se,su,dy,dz,bound⟩:=LR A B 3 J e jn en gd ed num ON BOD B5P 65536
  (by decide) (udv emb BOD 4 (by decide) (by decide+kernel)) Imv
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=8*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M→AM7 (A.WT B) U ON≤(M:ℤ) at bound
 have l1:(linear emb BOD).coeff 1≠0:=by
  rw[show 1=(2:ℕ)^0 by decide,uek]
  exact (map_ne_zero_iff emb (emb).injective).mpr (by decide+kernel)
 have dn:(S.J*S.e).derivative≠0:=by rwa[sj,se]
 by_cases d:8*65351≤8*U.natDegree+B.den.natDegree
 ·rcases uAny.L8 (algebraMap K L) f dn l1 with O1|MG
  ·left
   refine ⟨d,fun x=>?_⟩
   specialize O1 x
   have gn:C ((algebraMap K L) (A.gamma^4))≠0:=C_ne_zero.mpr
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (pow_ne_zero _ A.AoP))
   have ys:U.Separable:=uic (c:=C A.eta) B.coprime
   rw[sj,se,su,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero gn
     (Polynomial.map_ne_zero ys.ne_zero)),rootMultiplicity_C,zero_add] at O1
   exact O1 (rootMultiplicity_le_one_of_separable (ys.map (f:=algebraMap K L)) x)
  right
  have le:=bound _ (f.witness MG)
  omega
 right
 have MG:=uAny.RtF f dn l1 (A73.unt emb).dl ⟨_,_,A73.Da6 emb,(A73.unt emb).dy,by rw[A73.u0G,natDegree_C]⟩ (by omega)
 have le:=bound _ (f.witness MG)
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
