import ProximityPrize.SubmissionBinaryLower.Binary6407PointSurplus
import ProximityPrize.SubmissionBinaryLower.B6401KerD2
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JointMain67
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.ucG.H74
open Polynomial ukp u3V
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
local notation "φ" => (iterateFrobenius F[X] 2 6)
lemma resDiv {A B:F[X][X]} {q:F[X]} {a b s:ℕ}(e:s<=a+b)(c:∀j,j<s→q∣A.coeff j)(d:∀j,j<s→q∣B.coeff j):
 q^s∣resultant A B a b:=by
 let w:ℕ->F[X]:=fun j=>if j<s then q else 1
 have k:(∏j:Fin (a+b),w j.val)=q^s:=by
  rw[Fin.prod_univ_eq_prod_range w];have su:Finset.range s⊆Finset.range (a+b):=Finset.range_mono e;rw[<-Finset.prod_subset su (f:=w) (by intro i _ hi;exact if_neg (mt Finset.mem_range.mpr hi))]
  rw[Finset.prod_congr (rfl:Finset.range s=_) (g:=fun _=>q) (by intro i hi;exact if_pos (Finset.mem_range.mp hi))]
  simp
 rw[Polynomial.resultant,Matrix.det_apply];apply Finset.dvd_sum;intro σ _;rw[Units.smul_def,zsmul_eq_mul];apply dvd_mul_of_dvd_right;rw[<-k,<-Equiv.prod_comp σ (fun i=>w i.val)]
 apply Finset.prod_dvd_prod_of_dvd;intro i _;dsimp [w]
 split
 .rename_i h
  induction i using Fin.addCases <;> simp only[sylvester,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right] <;>
   split <;> first | exact dvd_zero _ | exact c _ (lt_of_le_of_lt (Nat.sub_le _ _) h) | exact d _ (lt_of_le_of_lt (Nat.sub_le _ _) h)
 exact one_dvd _
lemma shiftDiv {A:F[X][X]} {l:F[X]} {s:ℕ} {x w:F}(h:w^64=l.eval x)(c:(derivative l).eval x≠0)(a:(Polynomial.X-C x)^s∣eval₂ φ l A):
 ∀ j,j<s->j<64->Polynomial.X-C x∣(taylor (C w) A).coeff j:=by
 let q:=Polynomial.X-C x;have k:q≠0:=X_sub_C_ne_zero x;obtain ⟨r,hr⟩:=dvd_iff_isRoot.mpr (show IsRoot (l-C (l.eval x)) x by simp [IsRoot])
 have m:r.eval x≠0:=by
  have b:=congrArg (fun p:F[X]=> (derivative p).eval x) hr
  simp [derivative_mul] at b;exact b ▸ c
 let P:=taylor (C w) A
 have e:eval₂ φ (q*r) P=eval₂ φ l A:=by
  unfold P q;rw[taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,<-hr];rw[iterateFrobenius_def,show (2:ℕ)^6=64 by decide]
  rw[<-map_pow,h,sub_add_cancel]
 rw[<-e] at a;intro j
 induction j using Nat.strong_induction_on with
 | ind j ih =>
  intro g j64
  by_cases f:P.natDegree<j
  .change q∣P.coeff j;rw[coeff_eq_zero_of_natDegree_lt f];exact dvd_zero _
  let z:ℕ->F[X]:=fun i=>(P.coeff i)^64*(q*r)^i
  have dv:q^(j+1)∣∑i∈Finset.range (P.natDegree+1),z i:=by
   rw[eval₂_eq_sum_range] at a;simp only[iterateFrobenius_def,show (2:ℕ)^6=64 by decide] at a
   exact dvd_trans (pow_dvd_pow q g) a
  have sub:q^(j+1)∣∑i∈(Finset.range (P.natDegree+1)).erase j,z i:=by
   apply Finset.dvd_sum;intro i hi;rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with ij|ij
   .exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow q j64) (pow_dvd_pow_of_dvd (ih i ij (by omega) (by omega)) 64)) _
   exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow q ij) (pow_dvd_pow_of_dvd (dvd_mul_right q r) i)) _
  rw[<-Finset.add_sum_erase _ z (Finset.mem_range.mpr (show j<P.natDegree+1 by omega))] at dv
  have d:q^j*q∣q^j*((P.coeff j)^64*r^j):=by
   rw[<-pow_succ,mul_left_comm,<-mul_pow];exact (dvd_add_left sub).mp dv
  have ex:=dvd_iff_isRoot.mp ((mul_dvd_mul_iff_left (pow_ne_zero j k)).mp d);change (((P.coeff j)^64*r^j).eval x)=0 at ex;rw[eval_mul,eval_pow,eval_pow] at ex;exact dvd_iff_isRoot.mpr (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp ex).resolve_right (pow_ne_zero j m)))
lemma shiftAll {A:F[X][X]} {q w:F[X]}(h:∀ j,j<=A.natDegree→q∣(taylor w A).coeff j):
 C q∣A:=by
 have b:C q∣taylor w A:=by
  rw[C_dvd_iff_dvd_coeff];intro i
  by_cases c:i<=A.natDegree
  .exact h i c
  rw[coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor];omega)]
  exact dvd_zero _
 obtain ⟨P,hP⟩:=b;have a:=congrArg (taylor (-w)) hP;rw[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at a;exact ⟨_,a⟩
lemma height [PerfectRing F 2] [IsAlgClosed F] {A B:F[X][X]} {M l:F[X]} {m:ℕ}(d:A≠0)(p:B≠0)(f:IsRelPrime A B)(da:A.natDegree<=7)(db:B.natDegree<=7)(a:wdegBi 0 A<=m)(b:wdegBi 0 B<=m)
 {z:F}(y:derivative l=C z)(zn:z≠0)(n:M≠0)(ma:M∣eval₂ φ l A)(mb:M∣eval₂ φ l B):
 M.natDegree<=(A.natDegree+B.natDegree)*m:=by
 let R:=resultant A B A.natDegree B.natDegree
 have o:R≠0:=by
  apply u8Z A B d p;intro q a b
  have qn:q≠0:=by
   rintro rfl;exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective F[X] (RatFunc F))).mpr d (zero_dvd_iff.mp a)
  obtain ⟨g,gp,gn,gd,ga⟩:=u4M q qn
  have v:=f (gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans a))
    (gp.dvd_of_fraction_map_dvd_fraction_map (ga.dvd.trans b))
  exact ga.isUnit (v.map (Polynomial.mapRingHom _))
 have dv:M∣R:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots n;apply Multiset.le_iff_count.mpr;intro x;rw[count_roots,count_roots,le_rootMultiplicity_iff o];let s:=M.rootMultiplicity x;let w:=((frobeniusEquiv F 2).symm^[6]) (l.eval x);have k:w^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6;have h:(derivative l).eval x≠0:=by rw[y,eval_C];exact zn
  have c:(Polynomial.X-C x)^s∣M:=(le_rootMultiplicity_iff n).mp le_rfl;have ac:=shiftDiv k h (c.trans ma);have e:=shiftDiv k h (c.trans mb)
  have le:s<=A.natDegree+B.natDegree:=by
   by_contra! bad
   have r:C (Polynomial.X-C x)∣A:=shiftAll (w:=C w) (fun j hj=>ac j (by omega) (by omega))
   have t:C (Polynomial.X-C x)∣B:=shiftAll (w:=C w) (fun j hj=>e j (by omega) (by omega))
   exact not_isUnit_X_sub_C x (isUnit_C.mp (f r t))
  unfold R;rw[<-resultant_taylor A B (C w),natDegree_taylor,natDegree_taylor];exact resDiv le (fun i hi=>ac i hi (by omega)) (fun i hi=>e i hi (by omega))
 have q:=urX 0 m m A.natDegree B.natDegree A B a b le_rfl le_rfl;apply (natDegree_le_of_dvd dv o).trans;apply q.trans;rw[add_mul];omega
open ucw A67
def b8:List BF64:=[elt 0x352312efef907e1e,elt 0xc5a134c112368185,elt 0x811d863553b84320,elt 0xa25f046cc3f1a1d0]
def b4:List BF64:=[elt 0x4099e8c03c51cb56,elt 0x1640cd0c4e1c1b0c,elt 0xf3910aa18b6617b6]
def b0:List BF64:=[elt 0x3547e94e112477c8,elt 0xf0e69ac140dd7491,elt 0x9105f1af50eb0214]
private lemma id8:ucw.sq rowT=plus (plus b8 (ucw.scale (elt 0xb9e25a60db5f11d) ueg)) (ucw.scale (elt 0xb40a29d536fba614) rowT):=by decide +kernel
private lemma id4:rowY=plus (plus (plus (ucw.scale (elt 0x8a4f01d937e5ad23) ueg) (ucw.scale (elt 0xbab012093fc9647d) rowT)) (ucw.scale (elt 0xa12ac04ac13da52c) b8)) b4:=by decide +kernel
private lemma id0:ucw.sq b8=plus (plus (ucw.scale (elt 0x29e4d45747455537) rowT) (ucw.scale (elt 0xfca8a9dde390a31b) b8)) b0:=by decide +kernel
structure Basis (l y:F[X]) where
 t:F[X]
 z:F[X]
 r:F[X]
 u:F[X]
 q:F[X]
 β:F
 a:F
 b:F
 c:F
 d:F
 e:F
 f:F
 g:F
 dl:l.natDegree=32
 dt:t.natDegree=16
 dz:z.natDegree=8
 dr:r.natDegree=4
 du:u.natDegree<=4
 dq:q.natDegree<=1
 low:l^2=t+C β*l+q^64
 mid:t^2=z+C a*l+C b*t
 top:z^2=C c*t+C d*z+u
 high:y=C e*l+C f*t+C g*z+r
def basis (η:BF64 →+* F):Basis (linear η ueg) (linear η rowY) where
 t:=linear η rowT
 z:=linear η b8
 r:=linear η b4
 u:=linear η b0
 q:=linear η [elt 0x2cac6141d5191de5]
 β:=η (elt 0x927cc21a760e432c)
 a:=η (elt 0xb9e25a60db5f11d)
 b:=η (elt 0xb40a29d536fba614)
 c:=η (elt 0x29e4d45747455537)
 d:=η (elt 0xfca8a9dde390a31b)
 e:=η (elt 0x8a4f01d937e5ad23)
 f:=η (elt 0xbab012093fc9647d)
 g:=η (elt 0xa12ac04ac13da52c)
 dl:=(unt η).dl
 dt:=(unt η).dt
 dz:=udv η b8 3 (by decide) (by decide +kernel)
 dr:=udv η b4 2 (by decide) (by decide +kernel)
 du:=ujC η _ 2 (by decide)
 dq:=ujC η _ 0 (by decide)
 low:=(unt η).low
 mid:=by unfold linear;rw[<-lsq,id8,lplus,lplus,lscale,lscale];rfl
 top:=by unfold linear;rw[<-lsq,id0,lplus,lplus,lscale,lscale];rfl
 high:=by
  unfold linear
  conv=>lhs;rw[id4,lplus,lplus,lplus,lscale,lscale,lscale]
  rfl
variable {l y:F[X]}
def Span (l:F[X])(n:ℕ)(p:F[X]):Prop:=∃A:F[X][X],A.natDegree<=n /\ eval₂ φ l A=p
namespace Span
variable {m n:ℕ} {p q:F[X]}
lemma add (a:Span l m p)(b:Span l n q):Span l (max m n) (p+q):=by
 obtain ⟨A,da,rfl⟩:=a;obtain ⟨B,db,rfl⟩:=b
 exact ⟨A+B,(natDegree_add_le _ _).trans (max_le_max da db),eval₂_add _ _⟩
lemma mul (a:Span l m p)(b:Span l n q):Span l (m+n) (p*q):=by
 obtain ⟨A,da,rfl⟩:=a;obtain ⟨B,db,rfl⟩:=b
 exact ⟨A*B,natDegree_mul_le.trans (Nat.add_le_add da db),eval₂_mul _ _⟩
lemma inc (a:Span l m p)(h:m<=n):Span l n p:=by obtain ⟨A,da,rfl⟩:=a;exact ⟨A,da.trans h,rfl⟩
lemma block (l p:F[X]):Span l 0 (p^64):=by refine ⟨C p,by simp,?_⟩;rw[eval₂_C,iterateFrobenius_def];rfl
lemma sc [PerfectRing F 2](a:Span l m p)(k:F):Span l m (C k*p):=by
 let z:=((frobeniusEquiv F 2).symm^[6]) k;have c:z^64=k:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 k 6;have b:=(block l (C z)).mul a;rwa[<-map_pow,c,zero_add] at b
lemma lx (l:F[X]):Span l 1 l:=⟨Polynomial.X,by simp,eval₂_X _ _⟩
end Span
lemma wsub {A B:F[X][X]} {m k:ℕ}(a:wdegBiDom k A<=m)(b:wdegBiDom k B<=m):
 wdegBiDom k (A-B)<=m:=by
 rw[urH] at *;intro j i h;rw[coeff_sub,coeff_sub] at h
 by_cases v:(A.coeff j).coeff i=0
 .exact b j i (fun u=>h (by rw[v,u,sub_self]))
 exact a j i v
lemma wadd {A B:F[X][X]} {m k:ℕ}(a:wdegBiDom k A<=m)(b:wdegBiDom k B<=m):
 wdegBiDom k (A+B)<=m:=by
 rw[urH] at *;intro j i h;rw[coeff_add,coeff_add] at h
 by_cases v:(A.coeff j).coeff i=0
 .exact b j i (fun u=>h (by rw[v,u,zero_add]))
 exact a j i v
def Wt (m:ℕ)(P:F[X][X]):Prop:=∀j i,(P.coeff j).coeff i≠0->64*i+32*j<=m
namespace Wt
variable {A B:F[X][X]} {m n:ℕ}
lemma inc (a:Wt m A)(h:m<=n):Wt n A:=fun j i hi=>(a j i hi).trans h
lemma add (a:Wt m A)(b:Wt m B):Wt m (A+B):=by
 intro j i h;rw[coeff_add,coeff_add] at h
 by_cases v:(A.coeff j).coeff i=0
 .exact b j i (fun u=>h (by rw[v,u,zero_add]))
 exact a j i v
lemma sub (a:Wt m A)(b:Wt m B):Wt m (A-B):=by
 intro j i h;rw[coeff_sub,coeff_sub] at h
 by_cases v:(A.coeff j).coeff i=0
 .exact b j i (fun u=>h (by rw[v,u,sub_self]))
 exact a j i v
lemma mul (a:Wt m A)(b:Wt n B):Wt (m+n) (A*B):=by
 intro j i h;rw[coeff_mul,finsetSum_coeff] at h;obtain ⟨⟨u,v⟩,uv,d⟩:=Finset.exists_ne_zero_of_sum_ne_zero h;rw[coeff_mul] at d;obtain ⟨⟨r,t⟩,rt,g⟩:=Finset.exists_ne_zero_of_sum_ne_zero d;have e:u+v=j:=Finset.mem_antidiagonal.mp uv;have f:r+t=i:=Finset.mem_antidiagonal.mp rt;have k:=a u r (left_ne_zero_of_mul g);have z:=b v t (right_ne_zero_of_mul g);omega
lemma cons (p:F[X]):Wt (64*p.natDegree) (C p):=by
 intro j i h
 by_cases u:j=0
 .subst j;rw[coeff_C_zero] at h
  have:=le_natDegree_of_ne_zero h;omega
 simp [coeff_C,u] at h
lemma coeff (a:Wt m A) {j:ℕ}(h:A.coeff j≠0):64*(A.coeff j).natDegree+32*j<=m:=
 a j _ (leadingCoeff_ne_zero.mpr h)
end Wt
def Slot (l:F[X])(m:ℕ)(p:F[X]):Prop:=
 ∃A:F[X][X],Monic A /\ A.natDegree=m /\ Wt (32*m) A /\ eval₂ φ l A=p
namespace Slot
variable {m n:ℕ} {p q:F[X]}
lemma span (a:Slot l m p):Span l m p:=by obtain ⟨A,_,da,_,rfl⟩:=a;exact ⟨A,da.le,rfl⟩
lemma mul (a:Slot l m p)(b:Slot l n q):Slot l (m+n) (p*q):=by
 obtain ⟨A,ma,da,wa,rfl⟩:=a;obtain ⟨B,mb,db,wb,rfl⟩:=b
 refine ⟨A*B,ma.mul mb,by rw[natDegree_mul ma.ne_zero mb.ne_zero,da,db],?_,eval₂_mul _ _⟩
 exact (wa.mul wb).inc (by omega)
lemma trim (a:Slot l m p) {B:F[X][X]}(db:B.natDegree<m)(b:Wt (32*m) B):
 Slot l m (p-eval₂ φ l B):=by
 obtain ⟨A,ma,da,wa,rfl⟩:=a;rw[<-da] at db
 exact ⟨A-B,ma.sub_of_left (degree_lt_degree db),by rw[natDegree_sub_eq_left_of_natDegree_lt db,da],
  wa.sub b,eval₂_sub _⟩
lemma bump [PerfectRing F 2](a:Slot l m p)(b:Slot l n q)(f:n<m)(k:F):
 Slot l m (p-C k*q):=by
 let z:=((frobeniusEquiv F 2).symm^[6]) k;have c:z^64=k:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 k 6;obtain ⟨B,mb,db,wb,rfl⟩:=b
 by_cases d:z=0
 .rw[d,zero_pow (by decide)] at c;rw[<-c,map_zero,zero_mul,sub_zero];exact a
 have e:C (C z)≠(0:F[X][X]):=C_ne_zero.mpr (C_ne_zero.mpr d)
 have h:=a.trim (B:=C (C z)*B) (by rw[natDegree_mul e mb.ne_zero,natDegree_C,db];omega)
   (((Wt.cons (C z)).mul wb).inc (by rw[natDegree_C];omega))
 rwa[eval₂_mul,eval₂_C,iterateFrobenius_def,show (2:ℕ)^6=64 by decide,<-map_pow,c] at h
lemma lx (l:F[X]):Slot l 1 l:=by
 refine ⟨Polynomial.X,monic_X,natDegree_X,?_,eval₂_X _ _⟩;intro j i h;simp only[coeff_X] at h;split at h
 .rename_i hj;subst j;have:=le_natDegree_of_ne_zero h;rw[natDegree_one] at this;omega
 simp at h
lemma unit (l:F[X]):Slot l 0 1:=by
 refine ⟨1,monic_one,natDegree_one,?_,eval₂_one _ _⟩;rw[<-map_one (C:F[X] →+* F[X][X])];exact (Wt.cons 1).inc (by simp)
end Slot
variable [PerfectRing F 2]
namespace Basis
variable (s:Basis l y)
include s
lemma ts:Slot l 2 s.t:=by
 have h:=((Slot.lx l).mul (Slot.lx l)).bump (Slot.lx l) (by decide) s.β
 have a:=h.trim (B:=C s.q) (by rw[natDegree_C];decide) ((Wt.cons s.q).inc (by have:=s.dq;omega))
 rw[eval₂_C,iterateFrobenius_def,show (2:ℕ)^6=64 by decide,<-pow_two,s.low] at a
 convert a using 1
 ring
lemma zs:Slot l 4 s.z:=by
 have h:=((s.ts.mul s.ts).bump s.ts (by decide) s.b).bump (Slot.lx l) (by decide) s.a
 rw[<-pow_two,s.mid,add_sub_cancel_right,add_sub_cancel_right] at h;exact h
end Basis
def Cut (l:F[X])(m:ℕ)(p:F[X]):Prop:=∃a b,Span l 7 a /\ b.natDegree<=m /\ p=a+b
namespace Cut
variable {p q:F[X]} {m n:ℕ}
lemma easy (a:Span l n p)(b:n<=7):Cut l m p:=
 ⟨_,0,a.inc b,by simp,by simp⟩
lemma add (a:Cut l m p)(b:Cut l m q):Cut l m (p+q):=by
 obtain ⟨u,v,hu,hv,rfl⟩:=a;obtain ⟨r,t,hr,ht,rfl⟩:=b
 exact ⟨u+r,v+t,(hu.add hr).inc le_rfl,(natDegree_add_le _ _).trans (max_le hv ht),by ring⟩
lemma sc (a:Cut l m p)(k:F):Cut l m (C k*p):=by
 obtain ⟨u,v,hu,hv,rfl⟩:=a;exact ⟨_,_,hu.sc k,(natDegree_C_mul_le k v).trans hv,mul_add ..⟩
lemma block (a:Cut l m p)(r:F[X]) {d:ℕ}(b:64*r.natDegree+m<=d):Cut l d (r^64*p):=by
 obtain ⟨u,v,hu,hv,rfl⟩:=a;refine ⟨_,r^64*v,((Span.block l r).mul hu).inc (by decide),natDegree_mul_le.trans ?_,mul_add ..⟩
 rw[natDegree_pow];omega
end Cut
def idx (i:ℕ):ℕ:=i%2*32+i/2%2*16+i/4%2*8
lemma idx_inj {i j:ℕ}(a:i<=7)(b:j<=7)(d:idx i=idx j):i=j:=by interval_cases i <;> interval_cases j <;> norm_num [idx] at *
lemma idx_small {i:ℕ}(a:i<=7):idx i<64:=by unfold idx;omega
namespace Basis
variable (s:Basis l y)
include s
lemma zz {p:F[X]} {m d:ℕ}(a:Span l m p)(e:m<=3)(b:4+p.natDegree<=d):
 Cut l d (s.z*(p*s.z)):=by
 refine ⟨_,s.u*p,((((s.ts.span.sc s.c).add (s.zs.span.sc s.d)).mul a).inc (by omega)),
  natDegree_mul_le.trans ((Nat.add_le_add_right s.du _).trans b),?_⟩
 linear_combination p*s.top
lemma ttZ:∃P,Span l 6 P /\ s.t*(s.t*s.z)=P+s.u:=by
 refine ⟨_,(((s.ts.span.sc s.c).add (s.zs.span.sc s.d)).add
    ((((Span.lx l).sc s.a).add (s.ts.span.sc s.b)).mul s.zs.span)).inc (by decide),?_⟩
 linear_combination s.z*s.mid+s.top
lemma llZ:Cut l 56 (l*((l*s.t)*s.z)):=by
 obtain ⟨P,hp,ee⟩:=s.ttZ
 refine ⟨_,s.u,(hp.add (((((Span.lx l).sc s.β).add (Span.block l s.q)).mul
  s.ts.span).mul s.zs.span)).inc (by decide),s.du.trans (by decide),?_⟩
 linear_combination (s.t*s.z)*s.low+ee
lemma txZ:Cut l 56 (s.t*((l*s.t)*s.z)):=by
 obtain ⟨P,hp,ee⟩:=s.ttZ;refine ⟨_,l*s.u,((Span.lx l).mul hp).inc le_rfl,natDegree_mul_le.trans ?_,?_⟩
 .rw[s.dl];have:=s.du;omega
 linear_combination l*ee
lemma combine {p:F[X]} {m:ℕ}(a:Cut l m (l*p))(b:Cut l m (s.t*p))(c:Cut l m (s.z*p)):
 Cut l m ((y-s.r)*p):=by
 have d:=congrArg (fun t=>t-s.r) s.high
 rw[add_sub_cancel_right] at d;rw[d,add_mul,add_mul,mul_assoc,mul_assoc (C s.f),mul_assoc (C s.g)];exact ((a.sc s.e).add (b.sc s.f)).add (c.sc s.g)
lemma coord (i:ℕ)(n:i<=7):
 ∃p,Slot l i p /\ p≠0 /\ p.natDegree=idx i /\ Cut l (idx i) ((y-s.r)*p):=by
 have k {p:F[X]} {i:ℕ} (h:p.natDegree=i) (u:0 < i):p≠0:=by intro e;rw[e,natDegree_zero] at h;omega
 have c:=k s.dl (by decide)
 have f:=k s.dt (by decide)
 have j:=k s.dz (by decide)
 have b:=s.ts;have g:=s.zs;have a:=Slot.lx l;have m:=Slot.unit l
 interval_cases i
 .have he:=m
  refine ⟨_,he,one_ne_zero,by simp only[natDegree_one];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (a.span.mul he.span) (by decide)
  .exact Cut.easy (b.span.mul he.span) (by decide)
  .exact Cut.easy (g.span.mul he.span) (by decide)
 .have he:=a
  refine ⟨_,he,c,by rw[s.dl];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (a.span.mul he.span) (by decide)
  .exact Cut.easy (b.span.mul he.span) (by decide)
  .exact Cut.easy (g.span.mul he.span) (by decide)
 .have he:=b
  refine ⟨_,he,f,by rw[s.dt];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (a.span.mul he.span) (by decide)
  .exact Cut.easy (b.span.mul he.span) (by decide)
  .exact Cut.easy (g.span.mul he.span) (by decide)
 .have he:=(a.mul b)
  refine ⟨_,he,(mul_ne_zero c f),by rw[natDegree_mul c f,s.dl,s.dt];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (a.span.mul he.span) (by decide)
  .exact Cut.easy (b.span.mul he.span) (by decide)
  .exact Cut.easy (g.span.mul he.span) (by decide)
 .have he:=g
  refine ⟨_,he,j,by rw[s.dz];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (a.span.mul he.span) (by decide)
  .exact Cut.easy (b.span.mul he.span) (by decide)
  .simpa only[one_mul] using s.zz (d:=idx 4) m.span (by decide) (by rw[natDegree_one];decide)
 .have he:=(a.mul g)
  refine ⟨_,he,(mul_ne_zero c j),by rw[natDegree_mul c j,s.dl,s.dz];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (a.span.mul he.span) (by decide)
  .exact Cut.easy (b.span.mul he.span) (by decide)
  .exact s.zz (d:=idx 5) a.span (by decide) (by rw[s.dl];decide)
 .have he:=(b.mul g)
  refine ⟨_,he,(mul_ne_zero f j),by rw[natDegree_mul f j,s.dt,s.dz];rfl,s.combine ?_ ?_ ?_⟩
  .exact Cut.easy (a.span.mul he.span) (by decide)
  .obtain ⟨P,hp,ee⟩:=s.ttZ;exact ⟨_,_,hp.inc (by decide),s.du.trans (by decide),ee⟩
  .exact s.zz (d:=idx 6) b.span (by decide) (by rw[s.dt];decide)
 .have he:=((a.mul b).mul g)
  refine ⟨_,he,(mul_ne_zero (mul_ne_zero c f) j),by rw[natDegree_mul (mul_ne_zero c f) j,natDegree_mul c f,s.dl,s.dt,s.dz];rfl,s.combine ?_ ?_ ?_⟩
  .exact s.llZ
  .exact s.txZ
  .exact s.zz (d:=idx 7) (a.mul b).span (by decide) (by rw[natDegree_mul c f,s.dl,s.dt];decide)
end Basis
namespace Basis
variable (s:Basis l y)
include s
lemma slots {A:F[X][X]}(k:A≠0)(cap:A.natDegree<=7):
 let n:=eval₂ φ l A
 n≠0 /\ (∃i≤A.natDegree,n.natDegree%64=idx i) /\
 Wt (n.natDegree+32*A.natDegree) A /\
 Cut l n.natDegree ((y-s.r)*n):=by
 generalize h:A.natDegree=v at cap ⊢
 induction v using Nat.strong_induction_on generalizing A with
 | ind v ih =>
  intro n
  obtain ⟨p,⟨P,mp,dp,wp,ep⟩,pn,pd,cp⟩:=s.coord v cap
  let c:=A.leadingCoeff
  have g:c≠0:=leadingCoeff_ne_zero.mpr k
  let Q:=C c*P
  let R:=A-Q
  let w:=c^64*p
  have wn:w≠0:=mul_ne_zero (pow_ne_zero _ g) pn
  have x:w.natDegree=64*c.natDegree+idx v:=by
   unfold w;rw[natDegree_mul (pow_ne_zero _ g) pn,natDegree_pow,pd]
  have wr:w.natDegree%64=idx v:=by rw[x];have:=idx_small cap;omega
  have qn:Q≠0:=mul_ne_zero (C_ne_zero.mpr g) mp.ne_zero
  have dq:Q.natDegree=v:=by
   unfold Q;rw[natDegree_mul (C_ne_zero.mpr g) mp.ne_zero,natDegree_C,dp,zero_add]
  have qw:Wt (w.natDegree+32*v) Q:=by
   exact ((Wt.cons c).mul wp).inc (by omega)
  have we:eval₂ φ l Q=w:=by
   unfold Q;rw[eval₂_mul,ep,eval₂_C,iterateFrobenius_def];rfl
  have f:A=R+Q:=(sub_add_cancel A Q).symm
  have wc:Cut l w.natDegree ((y-s.r)*w):=by
   unfold w at *
   rw[mul_left_comm]
   exact cp.block c x.ge
  by_cases r:R=0
  .have e:A=Q:=by rw[r,zero_add] at f;exact f
   unfold n;rw[e,we]
   exact ⟨wn,⟨v,le_rfl,wr⟩,qw,wc⟩
  have m:R.natDegree<v:=by
   rw[<-h]
   apply natDegree_lt_natDegree r
   apply degree_sub_lt_left _ k
   .unfold Q;rw[leadingCoeff_mul,leadingCoeff_C,mp.leadingCoeff,mul_one]
   rw[degree_eq_natDegree k,degree_eq_natDegree qn,h,dq]
  let t:=eval₂ φ l R
  obtain ⟨tn,⟨i,iv,ri⟩,tw,tc⟩:=ih _ m r rfl (by omega)
  have nt:n=t+w:=by unfold n;rw[f,eval₂_add,we]
  have ne:t.natDegree≠w.natDegree:=by
   intro d
   have u:idx i=idx v:=ri.symm.trans ((congrArg (·%64) d).trans wr)
   have aa:=idx_inj (iv.trans (m.le.trans cap)) cap u
   omega
  have nd:n.natDegree=max t.natDegree w.natDegree:=by rw[nt,dom67 ne]
  have n0:n≠0:=by intro z;rw[z,natDegree_zero] at nd;omega
  refine ⟨n0,?_,?_,?_⟩
  .obtain le|le:=le_total t.natDegree w.natDegree
   .exact ⟨v,le_rfl,by rw[nd,max_eq_right le,wr]⟩
   exact ⟨i,iv.trans m.le,by rw[nd,max_eq_left le];exact ri⟩
  .change Wt (t.natDegree+32*R.natDegree) R at tw
   rw[f];exact (tw.inc (by omega)).add (qw.inc (by omega))
  have o {j:ℕ} {a:F[X]} (c:Cut l j a) (le:j<=n.natDegree):Cut l n.natDegree a:=by
   obtain ⟨u,b,hu,hb,f⟩:=c
   exact ⟨u,b,hu,hb.trans le,f⟩
  have q:=(o tc (show t.natDegree<=n.natDegree by omega)).add (o wc (by omega))
  rw[<-mul_add,<-nt] at q
  exact q
end Basis
namespace Basis
variable (s:Basis l y)
include s
lemma residue {p:F[X]}(h:Span l 7 p):p.natDegree%8=0:=by
 obtain ⟨A,ha,rfl⟩:=h
 by_cases an:A=0
 .simp[an]
 obtain ⟨i,iv,ri⟩:=(s.slots an ha).2.1;unfold idx at ri;omega
lemma jump {A B:F[X][X]} {p e:F[X]}(w:A≠0)(h:A.natDegree<=7)(db:B.natDegree<=7)(j:e≠0)(f:p*eval₂ φ l A=e*(y*eval₂ φ l A+eval₂ φ l B)):
 e.natDegree+4=p.natDegree \/ ∃i:ℕ,1 <= i /\ e.natDegree+8*i=p.natDegree:=by
 let n:=eval₂ φ l A;let t:=eval₂ φ l B;have hn:Span l 7 n:=⟨_,h,rfl⟩;have ht:Span l 7 t:=⟨_,db,rfl⟩;obtain ⟨nn,_,_,U,V,hu,hv,rel⟩:=s.slots w h;change (y-s.r)*n=U+V at rel;have dn:=s.residue hn;have x:=s.residue (hu.add ht);have rn:s.r≠0:=by intro z;have:=s.dr;rw[z,natDegree_zero] at this;omega
 have dv:(s.r*n+V).natDegree=4+n.natDegree:=by
  have dd:(s.r*n).natDegree=4+n.natDegree:=by rw[natDegree_mul rn nn,s.dr]
  change V.natDegree<=n.natDegree at hv;rw[natDegree_add_eq_left_of_natDegree_lt (show V.natDegree<(s.r*n).natDegree by omega),dd]
 have q:y*n+t=s.r*n+V+(U+t):=by linear_combination rel
 have c:(y*n+t).natDegree=max (4+n.natDegree) (U+t).natDegree:=by
  rw[q,dom67 (by omega),dv]
 have ne:y*n+t≠0:=by intro z;rw[z,natDegree_zero] at c;omega
 change p*n=e*(y*n+t) at f;have pn:p≠0:=left_ne_zero_of_mul (f.symm ▸ mul_ne_zero j ne);have d:=congrArg Polynomial.natDegree f;rw[natDegree_mul pn nn,natDegree_mul j ne] at d
 by_cases g:e.natDegree+4=p.natDegree
 .exact Or.inl g
 have hi:4+n.natDegree<=(U+t).natDegree:=by
  by_contra! bad
  rw[c,max_eq_left bad.le] at d;exact g (Nat.add_right_cancel (show e.natDegree+4+n.natDegree=p.natDegree+n.natDegree by rw[add_assoc];exact d.symm))
 rw[c,max_eq_right hi] at d;obtain ⟨a,ha⟩:=Nat.dvd_of_mod_eq_zero dn;obtain ⟨b,hb⟩:=Nat.dvd_of_mod_eq_zero x;have m:n.natDegree=8*a:=ha;have o:(U+t).natDegree=8*b:=hb;rw[m,o] at d hi;have v:a<=b:=by omega
 obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le v;rw[e,Nat.mul_add] at d hi;exact Or.inr ⟨k,by omega,by omega⟩
end Basis
local notation "ι" => (algebraMap F[X] (RatFunc F))
def form (A:F[X][X])(p e:F[X])(j:ℕ):F[X]:=
 A.coeff j*p^j*e^(A.natDegree-j)
def hom (A:F[X][X])(p e:F[X]):F[X]:=
 ∑j∈Finset.range (A.natDegree+1),form A p e j
lemma hom_eq (A:F[X][X]) {p e:F[X]}(b:e≠0):
 ι (hom A p e)=eval₂ ι (ι p/ι e) A*ι e^A.natDegree:=by
 have a:ι e≠0:=fun z=>b ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
 unfold hom form;rw[map_sum,eval₂_eq_sum_range,Finset.sum_mul];apply Finset.sum_congr rfl;intro j hj;have c:j<=A.natDegree:=by simpa using Finset.mem_range.mp hj
 rw[map_mul,map_mul,map_pow,map_pow,div_pow,div_eq_mul_inv,pow_sub₀ _ a c] <;>ring
lemma homogenize {A B:F[X][X]} {p e h:F[X]}(a:e≠0)(b:eval₂ ι (ι p/ι e) A*ι h=eval₂ ι (ι p/ι e) B):
 hom A p e*h*e^B.natDegree=hom B p e*e^A.natDegree:=by
 apply IsFractionRing.injective F[X] (RatFunc F);rw[map_mul,map_mul,map_mul,map_pow,map_pow,hom_eq A a,hom_eq B a,<-b];ring
lemma first {A B:F[X][X]} {p e h:F[X]}(c:e≠0)(b:IsCoprime e p)(d:A.natDegree<B.natDegree)(a:hom A p e*h*e^B.natDegree=hom B p e*e^A.natDegree):
 e∣B.leadingCoeff:=by
 have ud:e∣hom B p e:=by
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_lt d;rw[hk,pow_succ,pow_add] at a;refine ⟨hom A p e*h*e^k,mul_right_cancel₀ (pow_ne_zero A.natDegree c) ?_⟩;linear_combination -a
 unfold hom at ud;rw[Finset.sum_range_succ] at ud
 have f:e∣∑i∈Finset.range B.natDegree,form B p e i:=by
  apply Finset.dvd_sum;intro i hi
  exact dvd_mul_of_dvd_right (dvd_pow_self e (by have:=Finset.mem_range.mp hi;omega)) _
 have le:=(dvd_add_right f).mp ud;rw[form,tsub_self,pow_zero,mul_one,coeff_natDegree] at le;exact b.pow_right.dvd_of_dvd_mul_right le
lemma degForm {A:F[X][X]} {p e:F[X]} {d j:ℕ}(a:p.natDegree=e.natDegree+d)(b:j<=A.natDegree):
 (form A p e j).natDegree<=(A.coeff j).natDegree+A.natDegree*e.natDegree+j*d:=by
 apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le (le_refl _)).trans;rw[natDegree_pow,natDegree_pow,a,Nat.sub_mul,Nat.mul_add];have:=Nat.mul_le_mul_right e.natDegree b;omega
lemma degHom {A:F[X][X]} {p e:F[X]} {d m:ℕ}(b:p.natDegree=e.natDegree+d)(c:∀i,(A.coeff i).natDegree<=m):
 (hom A p e).natDegree<=m+A.natDegree*e.natDegree+A.natDegree*d:=by
 apply natDegree_sum_le_of_forall_le;intro j hj;have a:j<=A.natDegree:=by simpa using Finset.mem_range.mp hj
 exact (degForm b a).trans (Nat.add_le_add (Nat.add_le_add_right (c j) _) (Nat.mul_le_mul_right _ a))
lemma topHom {A:F[X][X]} {p e:F[X]} {d:ℕ}(g:p.natDegree=e.natDegree+d)(f:A≠0)(m:p≠0)(cap:∀i,i<A.natDegree->(A.coeff i).natDegree<(A.natDegree-i)*d):
 hom A p e≠0 /\ (hom A p e).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d:=by
 unfold hom;rw[Finset.sum_range_succ,show form A p e A.natDegree=A.leadingCoeff*p^A.natDegree by simp [form]]
 have l:=mul_ne_zero (leadingCoeff_ne_zero.mpr f) (pow_ne_zero A.natDegree m)
 have a:(A.leadingCoeff*p^A.natDegree).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d:=by
  rw[natDegree_mul (leadingCoeff_ne_zero.mpr f) (pow_ne_zero _ m),natDegree_pow,g];ring
 by_cases ad:A.natDegree=0
 .rw[ad,Finset.range_zero,Finset.sum_empty,zero_add]
  rw[ad] at l a;exact ⟨l,a⟩
 have b:(∑j∈Finset.range A.natDegree,form A p e j).natDegree<(A.leadingCoeff*p^A.natDegree).natDegree:=by
  have n:=cap 0 (by omega)
  rw[tsub_zero] at n;apply lt_of_le_of_lt _ (show (A.leadingCoeff*p^A.natDegree).natDegree-1<(A.leadingCoeff*p^A.natDegree).natDegree by omega)
  apply natDegree_sum_le_of_forall_le;intro i hi;have k:=Finset.mem_range.mp hi;have c:=cap i k;rw[Nat.sub_mul] at c;apply (degForm g k.le).trans;omega
 rw[natDegree_add_eq_right_of_natDegree_lt b];exact ⟨by intro e;have h:=natDegree_add_eq_right_of_natDegree_lt b;rw[e,natDegree_zero] at h;omega,a⟩
def Range (c n:ℕ):Prop:=(n=4 /\ c<=170) \/ (n=5 /\ c<=129) \/ (n=6 /\ c<=101) \/ (n=7 /\ c<=81)
lemma rough {c n m M r a b e:ℕ}(d:Range c n)(f:a<=n)(g:b<=n)(l:e+4<=c)(j:M<=(a+b)*m)(k:r=e+M)(h:64*m<=max (r+32*a) (max (c+M) (32+r)+32*b)):
 m<=6 /\ r+32<256:=by
 have i:=j.trans (Nat.mul_le_mul_right m (Nat.add_le_add f g));unfold Range at d;rcases d with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num at i <;> omega
lemma delta {a b d m q:ℕ}(db:b<=7)(f:4<=d)(ub:d<=170)(e:d=4\/∃i:ℕ,1 <= i /\ 8*i=d)(h:m<=6)(j:q<=6)(c:m+a*d+512=q+b*d):b=a+4 /\ d=128:=by
 have lt:a<=b:=by
  by_contra! u
  have:=Nat.mul_le_mul_right d u.le;omega
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le lt;rw[add_mul] at c;have g:k<=7:=by omega
 interval_cases k <;> rcases e with rfl|⟨i,_,di⟩ <;> omega
lemma fine {c n m M a b e:ℕ}(d:Range c n)(g:b<=n)(j:c=e+128)(f:b=a+4)(i:e<=m)(l:M<=(a+b)*m)(h:64*m<=max (e+M+32*a) (max (c+M) (32+(e+M))+32*b)):
 a<=1 /\ e+M<32:=by
 unfold Range at d;have k:a<=1:=by omega
 interval_cases a <;> subst b <;> omega
lemma wtSup {A:F[X][X]} {d:ℕ}(h:Wt d A):
 64*wdegBiDom 0 A<=d:=by
 have h0:wdegBiDom 0 A<=d/64:=by
  rw[urH];intro j i h1;have:=h j i h1;omega
 omega
lemma wcoeff {A:F[X][X]} {d:ℕ}(h:wdegBiDom 0 A<=d)(j:ℕ):(A.coeff j).natDegree<=d:=by
 by_cases z:A.coeff j=0
 .simp[z]
 have q:=(urH 0 d A).mp h j _ (leadingCoeff_ne_zero.mpr z);simpa using q
lemma wtFinal {A:F[X][X]} {r:ℕ}(h:Wt (r+32*A.natDegree) A)(c:r+32<256)(m:wdegBiDom 0 A<=6) {d:ℕ}(a:4<=d):
 ∀j,j<A.natDegree->(A.coeff j).natDegree<(A.natDegree-j)*d:=by
 intro j hj;have u:=Nat.mul_le_mul_left (A.natDegree-j) a;have z:=wcoeff m j
 by_cases zz:A.coeff j=0
 .rw[zz,natDegree_zero];omega
 have:=h.coeff zz;omega
lemma wtTiny {A:F[X][X]} {l:F[X]}(a:A.natDegree<=1)(i:A≠0)(b:l.natDegree=32)(h:Wt ((eval₂ φ l A).natDegree+32*A.natDegree) A)(c:(eval₂ φ l A).natDegree<32):
 A.natDegree=0 /\ (eval₂ φ l A).natDegree=0:=by
 have f:(A.coeff 0).natDegree=0:=by
  by_cases z:A.coeff 0=0
  .simp[z]
  have:=h.coeff z;omega
 by_cases v:A.natDegree=0
 .refine ⟨v,?_⟩
  rw[eq_C_of_natDegree_eq_zero v,eval₂_C,iterateFrobenius_def,natDegree_pow,f,mul_zero]
 have n:A.natDegree=1:=by omega
 have g:A.coeff 1≠0:=by rw[<-n];exact leadingCoeff_ne_zero.mpr i
 have e:l≠0:=by intro z;rw[z,natDegree_zero] at b;omega
 rw[eval₂_eq_sum_range,n] at c;simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,mul_one,iterateFrobenius_def,show (2:ℕ)^6=64 by decide] at c
 have d:((A.coeff 0)^64).natDegree<((A.coeff 1)^64*l).natDegree:=by
  rw[natDegree_pow,f,natDegree_mul (pow_ne_zero _ g) e,b];omega
 rw[natDegree_add_eq_right_of_natDegree_lt d,natDegree_mul (pow_ne_zero _ g) e,b] at c;omega
lemma homGap {A B:F[X][X]} {p e h:F[X]} {d:ℕ}(b:e≠0)(g:h.natDegree=512)(a:hom A p e≠0)(f:hom A p e*h*e^B.natDegree=hom B p e*e^A.natDegree)(i:(hom A p e).natDegree=A.leadingCoeff.natDegree+A.natDegree*e.natDegree+A.natDegree*d):
 A.leadingCoeff.natDegree+A.natDegree*d+512+B.natDegree*e.natDegree=(hom B p e).natDegree:=by
 have c:h≠0:=by intro z;rw[z,natDegree_zero] at g;omega
 have j:hom B p e≠0:=left_ne_zero_of_mul (f ▸ mul_ne_zero (mul_ne_zero a c) (pow_ne_zero _ b));have k:=congrArg Polynomial.natDegree f
 rw[natDegree_mul (mul_ne_zero a c) (pow_ne_zero _ b),natDegree_mul a c,natDegree_mul j (pow_ne_zero _ b),
   natDegree_pow,natDegree_pow,i,g] at k
 omega
lemma size74 [IsAlgClosed F](η:BF64 →+* F)
 {A B:F[X][X]} {p e:F[X]} {n:ℕ}(f:Range (max p.natDegree e.natDegree) n)(b:A≠0)(q:B≠0)(co:IsRelPrime A B)(da:A.natDegree<=n)(db:B.natDegree<=n)(c:e≠0)(cp:IsCoprime e p)(ae:eval₂ ι (ι p/ι e) A*ι (linear η rowH)=eval₂ ι (ι p/ι e) B)(g:p*eval₂ φ (linear η ueg) A=e*(linear η rowY*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):
 A.natDegree=0 /\ A.leadingCoeff.natDegree=0 /\ B.natDegree=4 /\ p.natDegree=128 /\ e.natDegree=0 /\
 Wt 256 B:=by
 let l:=linear η ueg;let y:=linear η rowY;let s:=basis η;let N:=eval₂ φ l A;let T:=eval₂ φ l B;let m:=max (wdegBiDom 0 A) (wdegBiDom 0 B);have w:wdegBiDom 0 A<=m:=le_max_left _ _;have x:wdegBiDom 0 B<=m:=le_max_right _ _;have nn:n<=7:=by unfold Range at f;omega
 have r:=da.trans nn;have o:=db.trans nn;have nz:=(s.slots b r).1;have wa:=(s.slots b r).2.2.1;have wb:=(s.slots q o).2.2.1;change Wt (N.natDegree+32*A.natDegree) A at wa;change Wt (T.natDegree+32*B.natDegree) B at wb;have jump:=s.jump b r o c g;have ep:e.natDegree+4<=p.natDegree:=by rcases jump with h|⟨i,_,_⟩ <;> omega
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at ep;omega
 rw[max_eq_left (by omega:p.natDegree>=e.natDegree)] at f
 change p*N=e*(y*N+T) at g;obtain ⟨M,em⟩:=cp.dvd_of_dvd_mul_left (show e∣p*N from ⟨_,g⟩);have mn:M≠0:=by intro z;rw[z,mul_zero] at em;exact nz em
 have wm:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ c;rw[em] at g;linear_combination -g
 have v:N.natDegree=e.natDegree+M.natDegree:=by rw[em,natDegree_mul c mn]
 obtain ⟨k,kn,dk⟩:=u1v η
 have hr:M.natDegree<=(A.natDegree+B.natDegree)*m:=
  height b q co r o w x dk kn mn (by change M∣N;rw[em];exact dvd_mul_left ..)
   (by change M∣T;rw[wm];exact dvd_mul_left ..)
 have ac:T.natDegree<=max (p.natDegree+M.natDegree) (32+N.natDegree):=by
  have eq:T=p*M-y*N:=by rw[em,wm];ring
  rw[eq];have dy:y.natDegree=32:=(unt η).dy;exact (natDegree_sub_le _ _).trans (max_le_max natDegree_mul_le (natDegree_mul_le.trans (by rw[dy])))
 have hw:64*m<=max (N.natDegree+32*A.natDegree) (max (p.natDegree+M.natDegree) (32+N.natDegree)+32*B.natDegree):=by
  have aa:=wtSup wa;have bb:=wtSup wb
  unfold m;obtain le|le:=le_total (wdegBiDom 0 A) (wdegBiDom 0 B)
  .rw[max_eq_right le]
   exact le_max_of_le_right (bb.trans (Nat.add_le_add_right ac _))
  rw[max_eq_left le];exact le_max_of_le_left aa
 obtain ⟨m6,small⟩:=rough f da db ep hr v hw;let d:=p.natDegree-e.natDegree;have t:p.natDegree=e.natDegree+d:=by unfold d;omega
 have d4:4<=d:=by omega
 have dv:d=4\/∃i:ℕ,1 <= i /\ 8*i=d:=by
  rcases jump with j|⟨i,ij,h⟩
  .exact Or.inl (by omega)
  .exact Or.inr ⟨i,ij,by omega⟩
 have ub:d<=170:=by clear*-f t;unfold Range at f;omega
 have ab:=homogenize c ae;obtain ⟨ag,ad⟩:=topHom t b pn (wtFinal wa small (w.trans m6) d4);have hd:=homGap c (degH67 η) ag ab ad;have mb:=x.trans m6;have bb:=degHom t (wcoeff mb)
 have dg:64<d:=by
  by_contra! le
  have:=Nat.mul_le_mul o le;omega
 have lg:∀j,j<B.natDegree->(B.coeff j).natDegree<(B.natDegree-j)*d:=by
  intro j hj;have:=Nat.mul_le_mul_right d (show 1<=B.natDegree-j by omega)
  have:=wcoeff mb j;omega
 obtain ⟨bg,bd⟩:=topHom t q pn lg;have ma:A.leadingCoeff.natDegree<=6:=wcoeff (w.trans m6) _;have af:B.leadingCoeff.natDegree<=6:=wcoeff mb _;obtain ⟨ba,dd⟩:=delta (a:=A.natDegree) o d4 ub dv ma af (by omega)
 have ee:e.natDegree<=m:=by
  exact (natDegree_le_of_dvd (first c cp (by omega) ab) (leadingCoeff_ne_zero.mpr q)).trans (wcoeff x _)
 rw[v] at hw;obtain ⟨a1,n32⟩:=fine f db (by omega) ba ee hr hw
 obtain ⟨a0,n0⟩:=wtTiny a1 b s.dl wa (v.trans_lt n32);change N.natDegree=0 at n0;have lea:=wa.coeff (leadingCoeff_ne_zero.mpr b);change 64*A.leadingCoeff.natDegree+32*A.natDegree<=_ at lea;exact ⟨a0,by omega,by omega,by omega,by omega,wb.inc (by omega)⟩
lemma sqBound {l y:F[X]}(s:Shape l y)(a b c:F[X]):
 let w:=a^64*l^2+b^64*l+c^64
 (a≠0->64*a.natDegree+16<=w.natDegree) /\
 (w.natDegree<=128→a.natDegree<=1 /\ b.natDegree<=1):=by
 intro w;let B:=C s.β*a^64+b^64;let G:=a^64*s.q+c^64;have ha:Block (a^64):=⟨a,rfl⟩;have i:Block B:=(ha.sc _).add ⟨b,rfl⟩;have j:Block G:=(ha.mul s.dq).add ⟨c,rfl⟩;have e:w=a^64*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain ⟨ab,bb,_,_⟩:=u4i s ha i j;rw[<-e,natDegree_pow] at ab;rw[<-e] at bb;have d:a≠0->64*a.natDegree+16<=w.natDegree:=fun n=>ab (pow_ne_zero _ n)
 refine ⟨d,?_⟩;intro h
 have g:a.natDegree<=1:=by
  by_cases z:a=0
  .simp[z]
  have:=d z;omega
 have db:B.natDegree<=96:=by
  by_cases z:B=0
  .simp[z]
  have:=bb z;omega
 have f:b^64=B-C s.β*a^64:=by unfold B;ring
 have k:64*b.natDegree<=96:=by
  rw[<-natDegree_pow,f];apply (natDegree_sub_le _ _).trans (max_le db _);apply (natDegree_C_mul_le _ _).trans;rw[natDegree_pow];omega
 exact ⟨g,by omega⟩
lemma d2zero (p:F[X]):derivative (p^2)=0:=by rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]
lemma d126 {t:F[X]}(dt:t.natDegree=128):(derivative t).natDegree<=126:=by
 have d:=natDegree_derivative_le t
 by_contra! bad
 have a:(derivative t).natDegree=127:=by omega
 have b:derivative t≠0:=by intro z;rw[z,natDegree_zero] at a;omega
 have w:=(leadingCoeff_ne_zero.mpr b);rw[leadingCoeff,a,coeff_derivative] at w
 have q:(128:F)=0:=by
  rw[show (128:F)=64*2 by ring,CharTwo.two_eq_zero,mul_zero]
 exact w (by norm_num;rw[q];exact Or.inr rfl)
lemma d1zero {p:F[X]}(d:p.natDegree<=1)(z:derivative p=0):p.natDegree=0:=by
 by_contra! bad
 have e:p.natDegree=1:=by omega
 have b:p≠0:=by intro c;rw[c,natDegree_zero] at e;omega
 have h:=(leadingCoeff_ne_zero.mpr b);rw[leadingCoeff,e] at h;have u:=congrArg (fun a:F[X]=>a.coeff 0) z
 simp[coeff_derivative] at u;exact h u
lemma simple {p:F[X]}(d:p.natDegree=0):derivative p=0:=by rw[eq_C_of_natDegree_eq_zero d,derivative_C]
lemma thin4 {t h a b c d g:F[X]}(dt:t.natDegree=128)(q:h.natDegree=512)(db:b.natDegree<=2)(o:c.natDegree<=3)(p:d.natDegree<=3)(l:g.natDegree<=4)(k:h=a*t^4+b*t^3+c*t^2+d*t+g):a.natDegree=0:=by
 by_cases e:a=0
 .simp[e]
 have n:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have s:(a*t^4).natDegree=a.natDegree+512:=by rw[natDegree_mul e (pow_ne_zero _ n),natDegree_pow,dt]
 have r:(b*t^3+c*t^2+d*t+g).natDegree<=386:=by
  have f:(b*t^3).natDegree<=386:=natDegree_mul_le.trans (by rw[natDegree_pow,dt];omega)
  have i:(c*t^2).natDegree<=386:=natDegree_mul_le.trans (by rw[natDegree_pow,dt];omega)
  have j:(d*t).natDegree<=386:=natDegree_mul_le.trans (by omega)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le f i)) j)) (l.trans (by decide)))
 have m:h=a*t^4+(b*t^3+c*t^2+d*t+g):=by rw[k];ring
 have v:=natDegree_add_eq_left_of_natDegree_lt (show (b*t^3+c*t^2+d*t+g).natDegree<(a*t^4).natDegree by omega)
 rw[<-m] at v;omega
lemma thin3 {l y t h a b c d g:F[X]}(s:Shape l y)(dt:t.natDegree=128)(k:(derivative h).natDegree=0)(x:(derivative l).natDegree=0)(ln:derivative l≠0)(dy:(derivative y).natDegree=0)(w:a.natDegree=0)(dc:c.natDegree<=3)(dd:d.natDegree<=3)(dg:g.natDegree<=4)(q:h=a*t^4+b*t^3+c*t^2+d*t+g)(m:t=y+(a^64*l^4+b^64*l^3+c^64*l^2+d^64*l+g^64)):
 b=0:=by
 have f:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have j (p:F[X]):derivative (p^4)=0:=by rw[show p^4=(p^2)^2 by ring,d2zero]
 have i (p:F[X]):derivative (p^3)=p^2*derivative p:=by
  rw[show p^3=p^2*p by ring,derivative_mul,d2zero,zero_mul,zero_add]
 have e:derivative h=derivative b*t^3+(b*t^2*derivative t+
    (derivative c*t^2+derivative d*t+d*derivative t+derivative g)):=by
  rw[q];simp only[map_add,derivative_mul,d2zero,i,j,simple w];ring
 have o:derivative t=derivative y+(b^64*l^2+d^64)*derivative l:=by
  conv=>lhs;rw[m]
  simp only[map_add,derivative_mul,d2zero,i,j,u0E];ring
 by_contra bn
 let u:=b^64*l^2+d^64
 have r:64*b.natDegree+16<=u.natDegree:=by
  simpa [u] using (sqBound s b 0 d).1 bn
 have un:u≠0:=by intro z;rw[z,natDegree_zero] at r;omega
 have du:(u*derivative l).natDegree=u.natDegree:=by rw[natDegree_mul un ln,x,add_zero]
 have n:(derivative t).natDegree=u.natDegree:=by
  rw[o,natDegree_add_eq_right_of_natDegree_lt (show (derivative y).natDegree<(u*derivative l).natDegree by omega),du]
 have td:=d126 dt;have bt:b.natDegree<=1:=by omega
 have nz:derivative t≠0:=by intro z;rw[z,natDegree_zero] at n;omega
 let V:=derivative c*t^2+derivative d*t+d*derivative t+derivative g
 have vd:V.natDegree<=258:=by
  have gc:=natDegree_derivative_le c;have gd:=natDegree_derivative_le d;have gg:=natDegree_derivative_le g;have v:(derivative c*t^2).natDegree<=258:=natDegree_mul_le.trans (by rw[natDegree_pow];omega)
  have d1:(derivative d*t).natDegree<=258:=natDegree_mul_le.trans (by omega)
  have e1:(d*derivative t).natDegree<=258:=natDegree_mul_le.trans (by omega)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le ((natDegree_add_le _ _).trans (max_le v d1)) e1)) (by omega))
 have br:(b*t^2*derivative t).natDegree=b.natDegree+256+(derivative t).natDegree:=by
  rw[natDegree_mul (mul_ne_zero bn (pow_ne_zero _ f)) nz,natDegree_mul bn (pow_ne_zero _ f),natDegree_pow,dt]
 have aa:(b*t^2*derivative t+V).natDegree=(b*t^2*derivative t).natDegree:=
  natDegree_add_eq_left_of_natDegree_lt (by omega)
 change derivative h=_+(b*t^2*derivative t+V) at e
 by_cases z:derivative b=0
 .rw[z,zero_mul,zero_add] at e;rw[e] at k;omega
 have bd:(derivative b*t^3).natDegree=(derivative b).natDegree+384:=by
  rw[natDegree_mul z (pow_ne_zero _ f),natDegree_pow,dt]
 rw[e,natDegree_add_eq_left_of_natDegree_lt (by omega)] at k
 omega
lemma thin2 {l y t h a c d g:F[X]}(s:Shape l y)(dt:t.natDegree=128)(j:(derivative h).natDegree=0)(f:a.natDegree=0)(w:g.natDegree<=4)(n:h=a*t^4+c*t^2+d*t+g)(m:t=y+(a^64*l^4+c^64*l^2+d^64*l+g^64)):
 c.natDegree=0 /\ d.natDegree=0:=by
 have k:t≠0:=by intro z;rw[z,natDegree_zero] at dt;omega
 have v:(c^64*l^2+d^64*l+g^64).natDegree<=128:=by
  have e:c^64*l^2+d^64*l+g^64=t-y-a^64*l^4:=by rw[m];ring
  rw[e];apply (natDegree_sub_le _ _).trans;refine max_le ((natDegree_sub_le _ _).trans (max_le dt.le (s.dy.trans_le (by decide)))) ?_
  apply natDegree_mul_le.trans;rw[natDegree_pow,natDegree_pow,f,s.dl]
 obtain ⟨c1,d1⟩:=(sqBound s c d g).2 v;have o (p:F[X]):derivative (p^4)=0:=by rw[show p^4=(p^2)^2 by ring,d2zero]
 have b:derivative h=derivative c*t^2+(derivative d*t+(d*derivative t+derivative g)):=by
  rw[n];simp only[map_add,derivative_mul,d2zero,o,simple f];ring
 have td:=d126 dt;have x:=natDegree_derivative_le g
 have r:(d*derivative t+derivative g).natDegree<=127:=
  (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (by omega))
 have i:derivative c=0:=by
  by_contra z
  have ud:=natDegree_derivative_le d
  have de:(derivative d*t+(d*derivative t+derivative g)).natDegree<=128:=
   (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (r.trans (by decide)))
  have q:=natDegree_mul z (pow_ne_zero 2 k);rw[natDegree_pow,dt] at q;rw[b,natDegree_add_eq_left_of_natDegree_lt (by omega)] at j;omega
 rw[i,zero_mul,zero_add] at b;refine ⟨d1zero c1 i,d1zero d1 ?_⟩
 by_contra z
 have q:=natDegree_mul z k;rw[b,natDegree_add_eq_left_of_natDegree_lt (by omega)] at j;omega
lemma join74 {l y t h a c d g:F[X]}(e:h=a*t^4+c*t^2+d*t+g)(b:t=y+(a^64*l^4+c^64*l^2+d^64*l+g^64)):
 y+h^64=t+d^64*(l+t^64)+c^64*(l+t^64)^2+a^64*(l+t^64)^4:=by
 rw[e,plus64,plus64,plus64,mul_pow,mul_pow,mul_pow,CharTwo.add_sq];rw[show (l+t^64)^4=((l+t^64)^2)^2 by ring,CharTwo.add_sq,CharTwo.add_sq]
 linear_combination (norm:=(ring_nf;try simp [CharTwo.two_eq_zero])) -b
lemma uAPg (η:BF64 →+* F):
 linear η row21=linear η ueg+(linear η ujv)^64:=by
 have j:row21=plus ueg (ucw.shift 6 ujv):=by decide +kernel
 unfold linear;rw[j,lplus,lshift];rfl
def NoSmall (η:BF64 →+* F):Prop:=∀ (U:F[X]) (x y z:F),
 linear η row21=U+C x*U^64+C y*U^128+C z*U^256->U.natDegree<16384->False
lemma uBgq (η:BF64 →+* F)(no:NoSmall η) {t a b c d g:F[X]}(dt:t.natDegree=128)(db:b.natDegree<=2)(k:c.natDegree<=3)(m:d.natDegree<=3)(i:g.natDegree<=4)(e:linear η rowH=a*t^4+b*t^3+c*t^2+d*t+g)(f:t=linear η rowY+(a^64*(linear η ueg)^4+b^64*(linear η ueg)^3+
  c^64*(linear η ueg)^2+d^64*linear η ueg+g^64)):False:=by
 have h:=thin4 dt (degH67 η) db k m i e;obtain ⟨r,nr,dr⟩:=u1v η
 have j:=thin3 (unt η) dt (by rw[u0G,natDegree_C])
  (by rw[dr,natDegree_C]) (by rw[dr];exact C_ne_zero.mpr nr)
  (by rw[u0G,natDegree_C]) h k m i e f
 rw[j,zero_mul,add_zero] at e;rw[j,zero_pow (by decide),zero_mul,add_zero] at f
 obtain ⟨cz,dz⟩:=thin2 (unt η) dt (by rw[u0G,natDegree_C]) h i e f
 obtain ⟨u,ue⟩:=natDegree_eq_zero.mp h;obtain ⟨v,ve⟩:=natDegree_eq_zero.mp cz;obtain ⟨w,we⟩:=natDegree_eq_zero.mp dz;let l:=linear η ueg;let U:=l+t^64;apply no U ((w^64)^64) ((v^64)^64) ((u^64)^64)
 .rw[uAPg,high67,join74 e f,<-ue,<-ve,<-we]
  change l+(t+(C w)^64*U+(C v)^64*U^2+(C u)^64*U^4)^64=_;simp only[plus64,mul_pow,map_pow,<-pow_mul];rw[<-add_assoc,<-add_assoc,<-add_assoc]
 apply lt_of_le_of_lt (natDegree_add_le _ _);have dl:l.natDegree=32:=(unt η).dl;rw[natDegree_pow,dl,dt];decide
lemma live {A:F[X][X]} {x y:F[X]}(yn:y≠0)(f:IsCoprime y x)(h:wdegBiDom 0 A<max x.natDegree y.natDegree)(a:A≠0):
 eval₂ ι (ι x/ι y) A≠0:=by
 let L:F[X][X]:=C y*Polynomial.X-C x;have b:L.coeff 0= -x:=by simp [L]
 have c:L.coeff 1=y:=by simp [L]
 have j:L.IsPrimitive:=by
  rw[isPrimitive_iff_isUnit_of_C_dvd];intro d hd;rw[C_dvd_iff_dvd_coeff] at hd;exact f.isRelPrime (show d∣y by rw[<-c];exact hd _) (show d∣x by simpa [b] using hd 0)
 intro z;have e:ι y≠0:=fun u=>yn ((IsFractionRing.injective F[X] (RatFunc F)) (u.trans (map_zero ι).symm))
 have g:L∣A:=by
  have dv:Polynomial.X-C (ι x/ι y)∣A.map ι:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_map];exact z)
  apply j.dvd_of_fraction_map_dvd_fraction_map (K:=RatFunc F)
  have le:L.map ι=C (ι y)*(Polynomial.X-C (ι x/ι y)):=by
   unfold L;rw[Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,Polynomial.map_C,mul_sub,<-map_mul,mul_div_cancel₀ _ e]
  rw[le];exact (isUnit_C.mpr e.isUnit).mul_left_dvd.mpr dv
 obtain ⟨v,eq⟩:=g;have i:L≠0:=by intro z;apply a;rw[eq,z,zero_mul]
 have l:v≠0:=by intro z;apply a;rw[eq,z,mul_zero]
 have k:=wcoeff (le_refl (wdegBiDom 0 L)) 0;have ly:=wcoeff (le_refl (wdegBiDom 0 L)) 1;rw[b,natDegree_neg] at k;rw[c] at ly
 rw[eq,uACf 0 i l] at h;omega
lemma uDGs [IsAlgClosed F](η:BF64 →+* F)(no:NoSmall η)
 {A B:F[X][X]} {p e:F[X]} {n:ℕ}(x:Range (max p.natDegree e.natDegree) n)(g:A≠0)(q:B≠0)(r:IsRelPrime A B)(w:A.natDegree<=n)(db:B.natDegree<=n)(c:e≠0)(s:IsCoprime e p)(d:eval₂ ι (ι p/ι e) A*ι (linear η rowH)=eval₂ ι (ι p/ι e) B)(b:p*eval₂ φ (linear η ueg) A=e*(linear η rowY*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):False:=by
 obtain ⟨a0,ca,b4,dp,de,wb⟩:=size74 η x g q r w db c s d b;obtain ⟨u,ue⟩:=natDegree_eq_zero.mp de;obtain ⟨v,ve⟩:=natDegree_eq_zero.mp ca;have un:u≠0:=by intro z;apply c;rw[<-ue,z,map_zero]
 have vn:v≠0:=by intro z;apply leadingCoeff_ne_zero.mpr g;rw[<-ve,z,map_zero]
 have m:A=C (C v):=by rw[ve,leadingCoeff,a0];exact eq_C_of_natDegree_eq_zero a0
 let t:=C u⁻¹*p;let D:=C (C v⁻¹)*B;have h:C u⁻¹*e=1:=by rw[<-ue,<-map_mul,inv_mul_cancel₀ un,map_one]
 have ac:C (C v⁻¹)*A=1:=by rw[m,<-map_mul,<-map_mul,inv_mul_cancel₀ vn,map_one,map_one]
 have dt:t.natDegree=128:=by
  unfold t;rw[natDegree_C_mul (inv_ne_zero un),dp]
 have wd:Wt 256 D:=((Wt.cons (C v⁻¹)).mul wb).inc (by rw[natDegree_C])
 have deg:D.natDegree<=4:=(natDegree_mul_le.trans (by rw[natDegree_C,b4,zero_add]))
 have cap (j k:ℕ) (u:256<64*(k+1)+32*j):(D.coeff j).natDegree<=k:=by
  by_cases z:D.coeff j=0
  .simp[z]
  have:=wd.coeff z;omega
 have tv:ι t=ι p/ι e:=by
  have o:ι e≠0:=fun z=>c ((IsFractionRing.injective F[X] (RatFunc F)) (z.trans (map_zero ι).symm))
  rw[eq_div_iff o,<-map_mul];unfold t;rw[mul_right_comm,h,one_mul]
 have i:linear η rowH=D.eval t:=by
  apply IsFractionRing.injective F[X] (RatFunc F);rw[<-eval₂_at_apply,tv];unfold D;rw[eval₂_mul,<-d,<-mul_assoc,<-eval₂_mul,ac,eval₂_one,one_mul]
 have up:t=linear η rowY+eval₂ φ (linear η ueg) D:=by
  let l:=linear η ueg;let y:=linear η rowY;let L:=eval₂ φ l A;let R:=eval₂ φ l B;let V:=eval₂ φ l (C (C v⁻¹));have eq:V*L=1:=by unfold V L;rw[<-eval₂_mul,ac,eval₂_one]
  change p*L=e*(y*L+R) at b;change t=y+eval₂ φ l D;unfold D;rw[eval₂_mul]
  change t=y+V*R
  have f:t*L=y*L+R:=by
   unfold t;rw[mul_assoc,b,<-mul_assoc,h,one_mul]
  linear_combination V*f-(t-y)*eq
 apply uBgq η no (a:=D.coeff 4) dt (cap 3 2 (by decide)) (cap 2 3 (by decide))
    (cap 1 3 (by decide)) (cap 0 4 (by decide))
 .rw[i,eval_eq_sum_range' (show D.natDegree<5 by omega)]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one];ring
 rw[eval₂_eq_sum_range' φ (show D.natDegree<5 by omega)] at up
 simp only[Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,pow_one,iterateFrobenius_def,
   show (2:ℕ)^6=64 by decide] at up
 linear_combination up
lemma cancelled [IsAlgClosed F](η:BF64 →+* F)(no:NoSmall η)
 {A B:F[X][X]} {p e:F[X]} {n:ℕ}(q:Range (max p.natDegree e.natDegree) n)(f:A.natDegree<=n)(db:B.natDegree<=n)(l:e≠0)(k:IsCoprime e p)(a:eval₂ ι (ι p/ι e) A≠0)(c:eval₂ φ (linear η ueg) A≠0)(b:eval₂ ι (ι p/ι e) A*ι (linear η rowH)=eval₂ ι (ι p/ι e) B)(d:p*eval₂ φ (linear η ueg) A=e*(linear η rowY*eval₂ φ (linear η ueg) A+eval₂ φ (linear η ueg) B)):False:=by
 have an:A≠0:=by intro z;rw[z,eval₂_zero] at a;exact a rfl
 have j:B≠0:=by
  intro z;rw[z,eval₂_zero] at b
  have m:ι (linear η rowH)=0:=(mul_eq_zero.mp b).resolve_left a;have o:linear η rowH=0:=(IsFractionRing.injective F[X] (RatFunc F)) (m.trans (map_zero ι).symm);have:=degH67 η;rw[o,natDegree_zero] at this;omega
 obtain ⟨P,Q,G,co,ga,gb⟩:=UniqueFactorizationMonoid.exists_reduced_factors A an B;rw[<-ga] at f a c;rw[<-gb] at db;rw[<-ga,<-gb,eval₂_mul,eval₂_mul] at d b;rw[eval₂_mul] at a c;have g:G≠0:=by intro z;rw[z,zero_mul] at ga;exact an ga.symm
 have h:P≠0:=by intro z;rw[z,mul_zero] at ga;exact an ga.symm
 have i:Q≠0:=by intro z;rw[z,mul_zero] at gb;exact j gb.symm
 rw[natDegree_mul g h] at f;rw[natDegree_mul g i] at db
 apply uDGs η no q h i co (by omega) (by omega) l k
 .apply mul_left_cancel₀ (left_ne_zero_of_mul a)
  rw[<-mul_assoc];exact b
 apply mul_left_cancel₀ (left_ne_zero_of_mul c);linear_combination d
end
end ProximityPrize.SubmissionBinaryLower.ucG.H74
