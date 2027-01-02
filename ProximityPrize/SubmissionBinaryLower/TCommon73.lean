import ProximityPrize.SubmissionBinaryLower.ConicU73
import ProximityPrize.SubmissionBinaryLower.LogRate72
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1100000
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.cUa
variable {a b g t m Ydeg78 w h r f q v s z u:ℕ}
lemma range(j:a+g=65536+t)(d:b+g=Ydeg78)
  (l:65351<=Ydeg78+t)(k:Ydeg78+t<=67499)
  (top:Ydeg78=max (32*t+16) (32*m))(n:32*w<=32*t+Ydeg78)
  (e:30*a+31*b<=31*w)(c:30*a<=31*h)(f:h+g=33*t+a)(low:Ydeg78+t<=67209∨t+156<=w):
  1910<=t/\t<=2045/\63000<=Ydeg78/\Ydeg78<=65600 /\
  1970<=a/\a<=4200/\b<=1620/\t+156<=w:=by
 omega
lemma roots(j:a+g=65536+t)(d:b+g=Ydeg78)
  (o:65351<=Ydeg78+t)(n:Ydeg78+t<=67499)
  (top:Ydeg78=max (32*t+16) (32*m))(B:32*w<=32*t+Ydeg78)
  (e:30*a+31*b<=31*w)(c:30*a<=31*h)(l:h+g=33*t+a)(low:Ydeg78+t<=67209∨t+156<=w)
  (zz:31*z<=a)(A:32*v=a+z)(x:s+z=v)(y:32*q+a=h+z)
  (k:32*f<=t+b+z)(p:32*r+16<=b+z+max (t+16) m)
  (uu:32*u<=b+z+max (t+16) m):
  z<=136/\60<=v/\v<=136/\s<=132/\f<=105/\q<=105/\r<=105/\u<=105:=by
 omega
lemma iI9(j:a+Ydeg78=65536+t)
  (e:65351<=Ydeg78+t)(d:Ydeg78+t<=67499)
  (top:Ydeg78=max (32*t+16) (32*m))
  (g:32*w<=32*t+Ydeg78)(c:w=33*t+a)
  (f:t%32=0)(b:a%32=0):
  (t=0\/t=32\/t=64)/\t<m/\m≠16+32*t+a:=by
 omega
lemma i1I(j:a+Ydeg78=65536+t)
  (e:65351<=Ydeg78+t)(d:Ydeg78+t<=67499)
  (top:Ydeg78=max (32*t+16) (32*m))
  (h:32*w<=32*t+Ydeg78)(c:w=33*t+a)
  (g:t%32=0)(b:a%32=0)(f:max m (16+32*t+a)%32=0):
  m=2048/\a=t/\(t=0\/t=32):=by
 omega
lemma flat(b:s<=129)(height:s+32*f=2048)
  (a:f%32=0\/f%32=16):f=64/\s=0:=by
 omega
end ProximityPrize.SubmissionBinaryLower.cUa
end
section
set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
namespace ProximityPrize.SubmissionBinaryLower.dAe
open BinaryField BF64
private abbrev e(n:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 n)
private def det(a b c d f g x y z:BF64):BF64:=
 a*(f*z+g*y)+b*(d*z+g*x)+c*(d*y+f*x)
private def a0:BF64:=e 9790303672268925674
private def a1:BF64:=e 12512217216284816199
private def a2:BF64:=e 15564115458513917550
private def b0:BF64:=e 6968005807143142718
private def b1:BF64:=e 6599959795977431681
private def b2:BF64:=e 6318006798845402184
private def c0:BF64:=e 12650599774402462991
private def c1:BF64:=e 6999958194050891920
private def c2:BF64:=e 11585076597524068211
private def d0:BF64:=e 2322049297448366215
private def d1:BF64:=e 7356811269969866638
private def d2:BF64:=e 495541006127658561
lemma i6f:a1*b2+b1*a2=e 8594864891177022293:=by decide+kernel
lemma f9b:det a0 b0 c0 a1 b1 c1 a2 b2 c2=e 7809581810461514349:=by decide+kernel
lemma jRn:det d0 b0 c0 d1 b1 c1 d2 b2 c2=e 14575842679936056251:=by decide+kernel
lemma jbI:det a0 d0 c0 a1 d1 c1 a2 d2 c2=e 17900466663577017690:=by decide+kernel
lemma roots:
 c0^32=e 17888673349677367955/\d0^32=e 10515810289841643478/\(e 17888673349677367955)^32=e 4988504664836800160 /\
 c1^32=e 7210186885956321138/\d1^32=e 10001370111586582592/\(e 7210186885956321138)^32=e 3972869077522383867 /\
 c2^32=e 6279147176467313812/\d2^32=e 1593829422508294271/\(e 6279147176467313812)^32=e 17193511660694567723:=by decide+kernel
lemma flags:e 8594864891177022293≠0/\e 7809581810461514349≠0/\e 17900466663577017690*(e 7809581810461514349)^32≠e 14575842679936056251*(e 14575842679936056251)^32:=by decide+kernel
end ProximityPrize.SubmissionBinaryLower.dAe
end
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open scoped BigOperators Classical
noncomputable section
namespace fw2
variable {F:Type} [Field F] [CharP F 2]
def LS(p:F[X]):F[X][X]:=taylor Polynomial.X (p.map C)
lemma aQ3(p:F[X])(i:ℕ):
  (LS p).coeff i=hasseDeriv i p:=by
 rw[LS,taylor_coeff,hasseDeriv_map,eval_map,eval₂_C_X]
lemma bcc(p:F[X]):(LS p).coeff 0=p:=by
 rw[aQ3,hasseDeriv_zero];rfl
def line(l a:F[X]):F[X][X]:=l.map C*LS a
lemma fQH{K:Type} [Field K](ι:F →+* K)(x:K)(l a:F[X])(i:ℕ):
  (((line l a).coeff i).map ι).eval x =
    ((l.map ι)*taylor x (a.map ι)).coeff i:=by
 let f:F[X] →+* K:=eval₂RingHom ι x
 have b:f.comp C=ι:=by ext y;simp[f]
 rw[eval_map]
 change f ((line l a).coeff i)=_
 rw[<-coeff_map,line,LS,Polynomial.map_mul,map_taylor,Polynomial.map_map,
   Polynomial.map_map,b,show f Polynomial.X=x by simp[f]]
private lemma cvJ{K:Type} [Field K](ι:F →+* K)(x:K)(l a:F[X])
   (j:a≠0)(k:l.coeff 0=0)(m:l.coeff 1≠0):
   ((line l a).coeff (1+rootMultiplicity x (a.map ι)) |>.map ι).eval x≠0:=by
 have c:(l.map ι).coeff 1≠0:=by rw[coeff_map];exact(map_ne_zero_iff ι ι.injective).mpr m
 have b:l.map ι≠0:=by intro h;rw[h,coeff_zero] at c;contradiction
 have d:(l.map ι).natTrailingDegree=1:=by
  have p:=natTrailingDegree_le_of_ne_zero c
  have q:=natTrailingDegree_ne_zero.mpr ⟨b,by rw[coeff_map,k,map_zero]⟩
  omega
 have g:taylor x (a.map ι)≠0:=fun e=>Polynomial.map_ne_zero (f:=ι) j ((taylor_eq_zero _ _).mp e)
 rw[fQH,rootMultiplicity_eq_natTrailingDegree,<-taylor_apply,<-d,<-natTrailingDegree_mul b g]
 exact coeff_natTrailingDegree_ne_zero.mpr (mul_ne_zero b g)
lemma order_pow{K:Type} [Field K](x:K)(p:K[X])(a:p≠0)(n:ℕ):
   rootMultiplicity x (p^n)=n*rootMultiplicity x p:=by
 induction n with
 | zero=>simp
 | succ i ih=>
  rw[pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i a) a),ih,Nat.succ_mul]
lemma luk{K:Type} [Field K](x:K)(p:K[X])(a:p.derivative≠0):
   rootMultiplicity x p<=rootMultiplicity x p.derivative+1:=by
 generalize h:rootMultiplicity x p=n
 cases n with
 | zero=>omega
 | succ n=>
  have b:(Polynomial.X-C x)^(n+1)∣p:=h ▸ pow_rootMultiplicity_dvd p x
  obtain⟨q,e⟩:=b
  suffices n<=rootMultiplicity x p.derivative by omega
  apply(le_rootMultiplicity_iff a).mpr
  rw[e,derivative_mul,derivative_pow,Nat.add_sub_cancel,pow_succ]
  apply dvd_add
  ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  ·exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
lemma chargePlus81(l a u:F[X])(k:a≠0)(p:u.derivative≠0)(r:a∣u)
    (s:l.coeff 0=0)(t:l.coeff 1≠0)
    (v:∀ i:ℕ,i<=31->a∣u.derivative*(line l a).coeff i):
    ∀ B:F[X],B≠0→IsCoprime a B→B∣u.derivative→30*a.natDegree+31*B.natDegree<=31*u.derivative.natDegree:=by
 let K:=AlgebraicClosure F
 let ι:F →+* K:=algebraMap F K
 let A:=a.map ι
 let W:=u.derivative.map ι
 have j:A≠0:=Polynomial.map_ne_zero k
 have d:W≠0:=Polynomial.map_ne_zero p
 have w:u≠0:=by intro h;rw[h,map_zero] at p;contradiction
 have f (x:K):30*rootMultiplicity x A<=31*rootMultiplicity x W:=by
  by_cases o:rootMultiplicity x A<=30
  ·let i:=1+rootMultiplicity x A
   let b:=((line l a).coeff i).map ι
   have m:b.eval x≠0:=cvJ ι x l a k s t
   have n:b≠0:=by intro z;rw[z,eval_zero] at m;contradiction
   have q:A∣W*b:=by
    have h:=Polynomial.map_dvd ι (v i (by unfold i;omega))
    rw[Polynomial.map_mul] at h;exact h
   have e:=rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero d n) q x
   rw[rootMultiplicity_mul (mul_ne_zero d n),rootMultiplicity_eq_zero (show ¬b.IsRoot x from m)] at e
   omega
  have e:rootMultiplicity x A<=rootMultiplicity x (u.map ι):=
    rootMultiplicity_le_rootMultiplicity_of_dvd (Polynomial.map_ne_zero w) (Polynomial.map_dvd ι r) x
  have c:=luk x (u.map ι) (by rw[derivative_map];exact d)
  rw[derivative_map] at c
  change _<=rootMultiplicity x W+1 at c
  omega
 have g:A^30∣W^31:=by
  rw[(IsAlgClosed.splits _).dvd_iff_roots_le_roots (pow_ne_zero 30 j) (pow_ne_zero 31 d),Multiset.le_iff_count]
  intro x
  rw[count_roots,count_roots,order_pow x A j,order_pow x W d]
  exact f x
 intro B bn co db
 have cm:IsCoprime A (B.map ι):=co.map (Polynomial.mapRingHom ι)
 have e:=(show IsCoprime (A^30) ((B.map ι)^31) from cm.pow).mul_dvd g
    (pow_dvd_pow_of_dvd (Polynomial.map_dvd ι db) 31)
 have y:=natDegree_le_of_dvd e (pow_ne_zero 31 d)
 rw[natDegree_mul (pow_ne_zero 30 j) (pow_ne_zero 31 (Polynomial.map_ne_zero bn)),natDegree_pow,
  natDegree_pow,natDegree_pow] at y
 unfold A W at y
 simpa only[natDegree_map] using y
lemma charge(l a u:F[X])(k:a≠0)(p:u.derivative≠0)(r:a∣u)
    (s:l.coeff 0=0)(t:l.coeff 1≠0)
    (v:∀ i:ℕ,i<=31->a∣u.derivative*(line l a).coeff i):
    30*a.natDegree<=31*u.derivative.natDegree:=by
 simpa using chargePlus81 l a u k p r s t v 1 one_ne_zero (isCoprime_one_right) (one_dvd _)
lemma aZC(p q:F[X]):LS (p*q)=LS p*LS q:=by
 rw[LS,Polynomial.map_mul,taylor_mul];rfl
lemma bz4(p q:F[X]):LS (p+q)=LS p+LS q:=by
 rw[LS,Polynomial.map_add,map_add];rfl
lemma eyD(p:F[X])(n:ℕ):LS (p^n)=(LS p)^n:=by
 rw[LS,Polynomial.map_pow,taylor_pow];rfl
lemma bz5{h:F[X]}(a:agF h):LS h=h.map C+C h:=by
 let φ:F →+* F[X][X]:=C.comp C
 have b:=a _ φ Polynomial.X (C Polynomial.X)
 have c:h.eval₂ φ Polynomial.X=h.map C:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_C_X]
 have d:h.eval₂ φ (C Polynomial.X)=C h:=by
  rw[eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],
     eval_map,eval₂_at_apply,eval_map,eval₂_C_X]
 rw[c,d,eval₂_eq_eval_map,show h.map φ=(h.map C).map C by rw[Polynomial.map_map],eval_map] at b
 exact b
lemma f8V{R:Type} [CommRing R](u v:R[X]):
  (u*v).coeff 1=u.coeff 0*v.coeff 1+u.coeff 1*v.coeff 0:=by
 rw[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>u.coeff i*v.coeff j) 1]
 simp[Finset.sum_range_succ]
lemma bOZ{h:F[X]}(a:agF h):h.coeff 0=0:=by
 have t:=congrArg (fun p:F[X][X]=>p.coeff 0) (bz5 a)
 simp only[bcc,coeff_add,coeff_map,coeff_C_zero] at t
 exact C_injective (add_right_cancel (t.symm.trans (zero_add _).symm) |>.trans (map_zero C).symm)
def ajy(J e B:F[X]):F[X][X]:=(C e*LS J-C J*LS e)*LS B
lemma a2f(J e B:F[X]):
   (ajy J e B).coeff 1=(J*e).derivative*B:=by
 rw[ajy,f8V,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
  bcc,bcc,bcc,aQ3 J,aQ3 e,hasseDeriv_one,derivative_mul]
 linear_combination -(J*e.derivative*B)*CharTwo.two_eq_zero (R:=F[X])
lemma bmE(l A:F[X])(a:l.coeff 0=0):
  (line l A).coeff 1=C (l.coeff 1)*A:=by
 rw[line,f8V,coeff_map,coeff_map,a,map_zero,zero_mul,zero_add,bcc]
def Small(p:F[X][X])(n:ℕ):Prop:= ∀ i,(p.coeff i).natDegree<=n
lemma Small.bWc(p:F[X]):Small (LS p) p.natDegree:=by
 intro i
 rw[aQ3]
 exact(natDegree_hasseDeriv_le _ _).trans (Nat.sub_le _ _)
lemma Small.row(p:F[X]):Small (p.map C) 0:=by
 intro i;rw[coeff_map,natDegree_C]
lemma Small.fixed(p:F[X]):Small (C p) p.natDegree:=by
 intro i;rw[coeff_C];split<;>simp
lemma Small.mul{p q:F[X][X]}{a b:ℕ}(h:Small p a)(k:Small q b):Small (p*q) (a+b):=by
 intro i
 rw[coeff_mul]
 apply natDegree_sum_le_of_forall_le
 intro j _
 exact natDegree_mul_le.trans (Nat.add_le_add (h _) (k _))
lemma Small.plus{p q:F[X][X]}{a b c:ℕ}(h:Small p a)(k:Small q b)
  (d:a<=c)(e:b<=c):Small (p+q) c:=by
 intro i
 rw[coeff_add]
 exact(natDegree_add_le _ _).trans (max_le ((h _).trans d) ((k _).trans e))
lemma Small.minus{p q:F[X][X]}{a b c:ℕ}(h:Small p a)(k:Small q b)
  (d:a<=c)(e:b<=c):Small (p-q) c:=by
 intro i
 rw[coeff_sub]
 exact(natDegree_sub_le _ _).trans (max_le ((h _).trans d) ((k _).trans e))
lemma fw6(J e B h p:F[X])(c:J=h*e+p)(b:agF h):
   Small (ajy J e B) (e.natDegree+max e.natDegree p.natDegree+B.natDegree):=by
 have a:C e*LS J-C J*LS e =
   (C e*h.map C*LS e+C e*LS p)-C p*LS e:=by
  rw[c,bz4,aZC,bz5 b,map_add,map_mul];ring
 rw[ajy,a]
 apply Small.mul _ (Small.bWc B)
 apply Small.minus _ ((Small.fixed p).mul (Small.bWc e)) le_rfl (by omega)
 exact(((Small.fixed e).mul (Small.row h)).mul (Small.bWc e)).plus
  ((Small.fixed e).mul (Small.bWc p)) (by omega) (by omega)
lemma hV1(l A:F[X]):Small (line l A) A.natDegree:=by
 simpa [line] using (Small.row l).mul (Small.bWc A)
lemma bY2(p:F[X]):
    ∃ q:F[X][X],LS (p^32)=C (p^32)+Polynomial.X^32*q:=by
 have a:Polynomial.X∣LS p-C p:=by rw[X_dvd_iff,coeff_sub,bcc,coeff_C_zero,sub_self]
 obtain⟨q,eq⟩:=a
 refine⟨q^32,?_⟩
 rw[eyD,sub_eq_iff_eq_add.mp eq,show (32:ℕ)=2^5 by decide,
    add_pow_char_pow _ _ 2,mul_pow,map_pow,add_comm]
lemma eqI(e p U l:F[X])(uu:U=l*e^32+p^32)(c:agF l):
  ∃ q:F[X][X],LS U=C U+l.map C*C (e^32)+Polynomial.X^32*q:=by
 obtain⟨a,ha⟩:=bY2 e
 obtain⟨b,hb⟩:=bY2 p
 refine⟨LS l*a+b,?_⟩
 rw[uu,bz4,aZC,ha,hb,bz5 c,map_add,map_mul];ring
lemma residue(e J U l p G A B:F[X])(jj:J=G*A)(d:U=G*B)
   (uu:U=l*e^32+p^32)(b:agF l)(i:ℕ)(f:i<32):
   G∣(ajy J e B).coeff i-e^33*(line l A).coeff i:=by
 obtain⟨q,eq⟩:=eqI e p U l uu b
 have a:LS J*LS B=LS U*LS A:=by rw[d,jj,aZC,aZC];ring
 let t:=C e*C B*LS A-C A*LS e*LS B
 have c:ajy J e B-C (e^33)*line l A =
    C G*t+Polynomial.X^32*(C e*q*LS A):=by
  unfold t ajy line
  rw[sub_mul,mul_assoc (C e),a,eq,d,jj,map_mul,map_mul,map_pow,map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) c
 simp only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt f),add_zero] at h
 exact⟨_,h⟩
lemma hWy(G v w:F[X])(e:G≠0)(a:G∣v-w)
  (c:v.natDegree<G.natDegree)(d:w.natDegree<G.natDegree):v=w:=by
 apply sub_eq_zero.mp
 by_contra h
 have b:=natDegree_le_of_dvd a h
 exact(not_le.mpr ((natDegree_sub_le _ _).trans_lt (max_lt c d))) b
private lemma dC2(J e U h l p G A B:F[X])(jj:J=G*A)(n:U=G*B)
    (uu:U=l*e^32+p^32)(f:agF l)(j:J=h*e+p)(b:agF h)
    (o:G≠0)(r:A≠0)(q:IsCoprime A B)(v:(J*e).derivative≠0)(u:l.coeff 1≠0)
    (a:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree):
    ∀ i:ℕ,i<32 ->
    (ajy J e B).coeff i*(line l A).coeff 1=(ajy J e B).coeff 1*(line l A).coeff i:=by
 intro i s
 let R:=ajy J e B
 let L:=line l A
 have c (k:ℕ)(hk:k<32):G∣R.coeff k-e^33*L.coeff k:=residue e J U l p G A B jj n uu f k hk
 have g:G∣R.coeff i*L.coeff 1-R.coeff 1*L.coeff i:=by
  have t:=dvd_sub (dvd_mul_of_dvd_left (c i (by omega)) (L.coeff 1))
    (dvd_mul_of_dvd_left (c 1 (by decide)) (L.coeff i))
  convert t using 1
  ring
 have d (k m:ℕ):(R.coeff k*L.coeff m).natDegree<G.natDegree:=
  natDegree_mul_le.trans_lt ((Nat.add_le_add (fw6 J e B h p j b k) (hV1 l A m)).trans_lt a)
 exact hWy _ _ _ o g (d i 1) (d 1 i)
lemma common(J e U h l p G A B:F[X])(jj:J=G*A)(o:U=G*B)
  (uu:U=l*e^32+p^32)(a:agF l)(n:J=h*e+p)(c:agF h)
  (q:G≠0)(f:A≠0)(d:IsCoprime A B)(m:(J*e).derivative≠0)(k:l.coeff 1≠0)
  (b:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree):
  30*A.natDegree<=31*(J*e).derivative.natDegree:=by
 have j:=bOZ a
 refine charge l A (J*e) f m (dvd_mul_of_dvd_left (by rw[jj];exact dvd_mul_left _ _) _) j k ?_
 intro i r
 have g:=dC2 J e U h l p G A B jj o uu a n c q f d m k b i (by omega)
 rw[bmE l A j,a2f] at g
 apply d.dvd_of_dvd_mul_left
 rw[<-mul_assoc,mul_comm B,<-g]
 exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
lemma commonPlus81(J e U h l p G A B:F[X])(jj:J=G*A)(o:U=G*B)
  (uu:U=l*e^32+p^32)(a:agF l)(n:J=h*e+p)(c:agF h)
  (q:G≠0)(f:A≠0)(d:IsCoprime A B)(m:(J*e).derivative≠0)(k:l.coeff 1≠0)
  (b:e.natDegree+max e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree):
  B≠0→B.Separable→30*A.natDegree+31*B.natDegree<=31*(J*e).derivative.natDegree:=by
 have j:=bOZ a
 intro bn sp
 have beam2:=dC2 J e U h l p G A B jj o uu a n c q f d m k b 2 (by decide)
 let v:=C e*LS J-C J*LS e
 have y:v.coeff 0=0:=by rw[show v=C e*LS J-C J*LS e from rfl,coeff_sub,coeff_C_mul,coeff_C_mul,bcc,bcc,mul_comm,sub_self]
 have D:v.coeff 1=(J*e).derivative:=by
  have a:LS (1:F[X])=1:=by simp[LS]
  have q:=a2f J e 1
  rw[ajy,a,mul_one,mul_one] at q
  exact q
 have r:(ajy J e B).coeff 2=v.coeff 2*B+(J*e).derivative*B.derivative:=by
  have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
  change (v*LS B).coeff 2=_
  rw[coeff_mul,h]
  simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
   Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,y,zero_mul,zero_add,
   bcc,aQ3 _ 1,hasseDeriv_one,D]
  ring
 rw[r,a2f,bmE _ _ j] at beam2
 have co:IsCoprime B (C (l.coeff 1)):=by
  refine⟨0,C ((l.coeff 1)⁻¹),?_⟩
  rw[zero_mul,zero_add,<-map_mul,inv_mul_cancel₀ k,map_one]
 have dv:B∣(J*e).derivative:=by
  have cb:IsCoprime B B.derivative:=(separable_def _).mp sp
  apply cb.dvd_of_dvd_mul_right
  apply (co.mul_right d.symm).dvd_of_dvd_mul_right
  refine⟨(J*e).derivative*(line l A).coeff 2-v.coeff 2*(C (l.coeff 1)*A),?_⟩
  linear_combination beam2
 refine chargePlus81 l A (J*e) f m (dvd_mul_of_dvd_left (by rw[jj];exact dvd_mul_left _ _) _) j k ?_ B bn d dv
 intro i r
 have g:=dC2 J e U h l p G A B jj o uu a n c q f d m k b i (by omega)
 rw[bmE l A j,a2f] at g
 apply d.dvd_of_dvd_mul_left
 rw[<-mul_assoc,mul_comm B,<-g]
 exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
lemma ds9(J U:F[X])(c:J≠0):
  ∃ G A B m n:F[X],G≠0/\J=G*A/\U=G*B/\IsCoprime A B/\G=J*m+U*n:=by
 let G:=EuclideanDomain.gcd J U
 obtain⟨A,ha⟩:=EuclideanDomain.gcd_dvd_left J U
 obtain⟨B,hb⟩:=EuclideanDomain.gcd_dvd_right J U
 change J=G*A at ha
 change U=G*B at hb
 have b:G≠0:=by intro z;rw[ha,z,zero_mul] at c;contradiction
 let m:=EuclideanDomain.gcdA J U
 let n:=EuclideanDomain.gcdB J U
 have a:G=J*m+U*n:=EuclideanDomain.gcd_eq_gcd_ab _ _
 refine⟨G,A,B,m,n,b,ha,hb,⟨m,n,?_⟩,a⟩
 apply mul_left_cancel₀ b
 rw[ha,hb] at a
 linear_combination -a
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
private def a5F(p:F[X]):Prop:=
 ∀ i:ℕ,0 < i->i < 32->(LS p).coeff i=0
private lemma gk9(F:Type) [Field F] [CharP F 2](d:ℕ):
    (d.choose (d%32):F)=1:=by
 let a:F[X]:=Polynomial.X
 have f:(a+1)^32=a^32+1:=by
  rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,one_pow]
 have c:a^32∣(a+1)^(32*(d/32))-1:=by
  rw[pow_mul,f]
  have g:=sub_dvd_pow_sub_pow (a^32+1) 1 (d/32)
  simpa using g
 obtain⟨r,hr⟩:=c
 have e:(a+1)^d=(a+1)^(d%32)+a^32*(r*(a+1)^(d%32)):=by
  calc
   _=(a+1)^(32*(d/32)+d%32):=by rw[Nat.div_add_mod _ _]
   _=(a+1)^(32*(d/32))*(a+1)^(d%32):=pow_add _ _ _
   _=_:=by rw[sub_eq_iff_eq_add.mp hr];ring
 have b:=congrArg (fun p:F[X]=>p.coeff (d%32)) e
 dsimp only[a] at b
 rw[coeff_X_add_one_pow,coeff_add,coeff_X_add_one_pow,Nat.choose_self,Nat.cast_one,
    coeff_X_pow_mul',if_neg (by omega),add_zero] at b
 exact b
private lemma a5F.bR0{p:F[X]}(h:a5F p):p.natDegree%32=0:=by
 by_contra d
 have c:=h (p.natDegree%32) (by omega) (by omega)
 rw[aQ3] at c
 have b:=congrArg (fun q:F[X]=>q.coeff (p.natDegree-p.natDegree%32)) c
 rw[hasseDeriv_coeff,show p.natDegree-p.natDegree%32+p.natDegree%32=p.natDegree by omega,
    gk9,one_mul,coeff_zero] at b
 have a:p≠0:=by intro z;rw[z,natDegree_zero] at d;contradiction
 exact leadingCoeff_ne_zero.mpr a b
private lemma a5F.mul{p q:F[X]}(a:a5F p)(b:a5F q):a5F (p*q):=by
 intro i d e
 rw[aZC,coeff_mul]
 apply Finset.sum_eq_zero
 rintro⟨j,k⟩ hjk
 have c:j+k=i:=Finset.mem_antidiagonal.mp hjk
 change (LS p).coeff j*(LS q).coeff k=0
 rcases eq_zero_or_pos j with h|h
 ·rw[b k (by omega) (by omega),mul_zero]
 rw[a j h (by omega),zero_mul]
private lemma a5F.add{p q:F[X]}(c:a5F p)(d:a5F q):a5F (p+q):=by
 intro i a b
 rw[bz4,coeff_add,c i a b,d i a b,add_zero]
private lemma cQi(p:F[X]):a5F (p^32):=by
 intro i a b
 obtain⟨q,hq⟩:=bY2 p
 rw[hq,coeff_add,coeff_X_pow_mul',if_neg (by omega),coeff_C,if_neg (by omega),add_zero]
private lemma dvh{A T:F[X]}(a:IsCoprime A T)
  (b: ∀ i:ℕ,0 < i->i<32->T*(LS A).coeff i=A*(LS T).coeff i):
  a5F A:=by
 intro i e c
 by_cases h:A.natDegree < i
 ·rw[aQ3,hasseDeriv_eq_zero_of_lt_natDegree A i h]
 have d:A∣(LS A).coeff i:=a.dvd_of_dvd_mul_left (by rw[b i e c];exact dvd_mul_right _ _)
 by_contra n
 have g:=natDegree_le_of_dvd d n
 rw[aQ3] at g
 have u:=natDegree_hasseDeriv_le A i
 omega
section
set_option maxHeartbeats 2500000
variable {S N P E U l T F₀:F[X]}
lemma erg(a:U=l*T^32+F₀^32)(c:agF l)
  (e:E=N^32*P+S*U)(i:ℕ)(f:i<32):
  (ajy E S 1).coeff i =
  N^32*(ajy P S 1).coeff i+S*T^32*(line l S).coeff i:=by
 obtain⟨r,hr⟩:=bY2 N
 obtain⟨v,hv⟩:=eqI T F₀ U l a c
 have d:LS (1:F[X])=1:=by simp[LS]
 have b:ajy E S 1 =
   C (N^32)*ajy P S 1+C (S*T^32)*line l S+
   Polynomial.X^32*(C S*(r*LS P+LS S*v)):=by
  rw[ajy,ajy,d,line,e,bz4,aZC,aZC,hr,hv,map_add,map_mul,map_mul,map_mul]
  ring
 have h:=congrArg (fun w:F[X][X]=>w.coeff i) b
 simpa only[coeff_add,coeff_C_mul,coeff_X_pow_mul',if_neg (not_le_of_gt f),add_zero] using h
lemma gaf(a:U=l*T^32+F₀^32)(c:agF l)
  (g:E=N^32*P+S*U)(s:E.natDegree+2*S.natDegree<32*N.natDegree):
  ∀ i:ℕ,i<32 ->
  (ajy P S 1).coeff i*(line l S).coeff 1 =
  (ajy P S 1).coeff 1*(line l S).coeff i:=by
 intro i p
 have r:N≠0:=by intro q;rw[q,natDegree_zero] at s;omega
 have b:N^32≠0:=pow_ne_zero _ r
 have f:LS (1:F[X])=1:=by simp[LS]
 have n:Small (ajy E S 1) (E.natDegree+S.natDegree):=by
  rw[ajy,f,mul_one]
  exact((Small.fixed S).mul (Small.bWc E)).minus
   ((Small.fixed E).mul (Small.bWc S)) (by omega) (le_refl _)
 have m (k j:ℕ):
   ((ajy E S 1).coeff k*(line l S).coeff j).natDegree<(N^32).natDegree:=by
  apply natDegree_mul_le.trans_lt
  apply(Nat.add_le_add (n k) (hV1 l S j)).trans_lt
  rw[natDegree_pow]
  omega
 have h:=erg a c g 1 (by decide)
 have e:=erg a c g i p
 have o:N^32∣(ajy E S 1).coeff i*(line l S).coeff 1 -
   (ajy E S 1).coeff 1*(line l S).coeff i:=by
  refine⟨(ajy P S 1).coeff i*(line l S).coeff 1 -
   (ajy P S 1).coeff 1*(line l S).coeff i,?_⟩
  rw[e,h]
  ring
 have d:=hWy _ _ _ b o (m i 1) (m 1 i)
 rw[e,h] at d
 apply mul_left_cancel₀ b
 linear_combination d
lemma izK(a:U=l*T^32+F₀^32)(b:agF l)
  (g:E=N^32*P+S*U)(e:l.coeff 1≠0)(d:S≠0)(f:T≠0)
  (j:(P*S).derivative=0):S.natDegree+32*T.natDegree<=E.natDegree:=by
 have h:=erg a b g 1 (by decide)
 rw[a2f,a2f,j,zero_mul,mul_zero,zero_add,mul_one,bmE l S (bOZ b)] at h
 have c:=(natDegree_derivative_le (E*S)).trans (Nat.sub_le _ _)
 rw[h,natDegree_mul (mul_ne_zero d (pow_ne_zero _ f)) (mul_ne_zero (C_ne_zero.mpr e) d),
  natDegree_mul d (pow_ne_zero _ f),natDegree_mul (C_ne_zero.mpr e) d,natDegree_pow,natDegree_C] at c
 have k:=c.trans natDegree_mul_le
 omega
end
section
set_option maxHeartbeats 2800000
lemma iAi{N P E S e p y M B a T D R U l:F[X]}
    (c:agF l)(d:l*T^32+D^32=e*B*a)
    (f:l*R^32+U^32=(p+y*e)*B*a)
    (r:R=e*(a*S)+(M+N^32)*T)
    (u:U=p*(a*S)+(M+N^32)*D)
    (h:P=B*(D+y*T))(g:E=B*(U+M*D+y*(R+M*T)))
    (k:(B*(R+M*T)).natDegree+2*S.natDegree<32*N.natDegree)
    (j:E.natDegree+2*S.natDegree<32*N.natDegree):
    (∀ i:ℕ,i<32->(ajy (B*T) S 1).coeff i*(line l S).coeff 1 =
        (ajy (B*T) S 1).coeff 1*(line l S).coeff i) /\
    (∀ i:ℕ,i<32->(ajy P S 1).coeff i*(line l S).coeff 1 =
        (ajy P S 1).coeff 1*(line l S).coeff i):=by
  have first:B*(R+M*T)=N^32*(B*T)+S*(l*T^32+D^32):=by
    rw[d,r]
    linear_combination (B*M*T)*CharTwo.two_eq_zero (R:=F[X])
  have b:E=N^32*P+S*(l*R^32+U^32):=by
    rw[g,h,f,u,r]
    linear_combination (B*M*(D+y*T))*CharTwo.two_eq_zero (R:=F[X])
  exact⟨gaf rfl c first k,gaf rfl c b j⟩
end
section
set_option maxHeartbeats 3700000
variable {l P S:F[X]}
private lemma dxi[PerfectRing F 2](p:F[X])(k:a5F p):
  ∃ a:F[X],p=a^32:=by
 let b (n:ℕ):=((frobeniusEquiv F 2).symm^[5]) (p.coeff n)
 refine⟨∑ n∈p.support,monomial (n/32) (b n),?_⟩
 have e:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[show (32:ℕ)=2^5 by decide,sum_pow_char_pow]
 refine e.trans (Finset.sum_congr rfl ?_)
 intro n j
 have l:n%32=0:=by
  by_contra h
  have d:=k (n%32) (by omega) (by omega)
  rw[aQ3] at d
  have c:=congrArg (fun f:F[X]=>f.coeff (n-n%32)) d
  rw[hasseDeriv_coeff,show n-n%32+n%32=n by omega,gk9,one_mul,coeff_zero] at c
  exact(mem_support_iff.mp j) c
 have g:b n^(2^5:ℕ)=p.coeff n:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 _ 5
 rw[monomial_pow,g,show n/(2^5)*(2^5)=n by norm_num;omega]
private lemma fJD(b:agF l)(m:S≠0)
    (n:∀ i:ℕ,i<32->(ajy P S 1).coeff i*(line l S).coeff 1=
        (ajy P S 1).coeff 1*(line l S).coeff i):
    ∀ i:ℕ,0 < i->i<32->C (l.coeff 1)*(LS (P*S^31)).coeff i=
        C (l.coeff i)*((P*S).derivative*S^30):=by
  let c:=C (l.coeff 1)
  let W:=(P*S).derivative
  let E:=C (c*S)*ajy P S 1-C W*line l S
  have j:Polynomial.X^32∣E:=by
    rw[X_pow_dvd_iff]
    intro i d
    have a:=n i d
    rw[bmE l S (bOZ b),a2f,mul_one,mul_comm] at a
    change (C (c*S)*ajy P S 1-C W*line l S).coeff i=0
    rw[coeff_sub,coeff_C_mul,coeff_C_mul]
    exact sub_eq_zero.mpr a
  have g:E*LS (S^31)=
      C (S^2*c)*LS (P*S^31)-(C (c*S*P)+C W*l.map C)*LS (S^32):=by
    have e:LS (1:F[X])=1:=by simp[LS]
    dsimp only[E]
    rw[ajy,e,mul_one,line,aZC]
    simp only[map_mul,map_pow,eyD]
    ring
  obtain⟨p,a⟩:=bY2 S
  have k:Polynomial.X^32∣C (S^2*c)*LS (P*S^31)-
      (C (c*S*P)+C W*l.map C)*C (S^32):=by
    have h:=dvd_mul_of_dvd_left j (LS (S^31))
    rw[g,a] at h
    obtain⟨r,hr⟩:=h
    refine⟨r+(C (c*S*P)+C W*l.map C)*p,?_⟩
    linear_combination hr
  intro i o d
  have f:=X_pow_dvd_iff.mp k i d
  rw[coeff_sub,coeff_C_mul,coeff_mul_C,coeff_add,coeff_C,if_neg (by omega),zero_add,
     coeff_C_mul,coeff_map] at f
  apply mul_left_cancel₀ (pow_ne_zero 2 m)
  change S^2*(c*(LS (P*S^31)).coeff i)=S^2*(C (l.coeff i)*(W*S^30))
  rw[<- mul_assoc,sub_eq_zero.mp f]
  ring
end
section
set_option maxHeartbeats 3200000
variable {l P S:F[X]}
private lemma fIt[PerfectRing F 2](c:agF l)(j:l.coeff 1≠0)(y:S≠0)
    (B:∀ i:ℕ,i<32->(ajy P S 1).coeff i*(line l S).coeff 1=
        (ajy P S 1).coeff 1*(line l S).coeff i):
    ∃ a b:F[X],P*S^31=l*b^32+a^32:=by
  let p:=P*S^31
  let r:=C ((l.coeff 1)⁻¹)*((P*S).derivative*S^30)
  have n:C (l.coeff 1)*r=(P*S).derivative*S^30:=by
    dsimp only[r]
    rw[<- mul_assoc,<-map_mul,mul_inv_cancel₀ j,map_one,one_mul]
  have g (i:ℕ)(f:0 < i)(d:i<32):(LS p).coeff i=C (l.coeff i)*r:=by
    apply mul_left_cancel₀ (C_ne_zero.mpr j)
    rw[mul_left_comm (C (l.coeff 1)) (C (l.coeff i)),n]
    exact fJD c y B i f d
  have w:Polynomial.X^32∣LS p-(C p+l.map C*C r):=by
    rw[X_pow_dvd_iff]
    intro i d
    rw[coeff_sub,coeff_add,coeff_mul_C,coeff_map]
    rcases eq_zero_or_pos i with h|h
    ·rw[h,bcc,coeff_C_zero,bOZ c,map_zero,zero_mul,add_zero,sub_self]
    rw[coeff_C,if_neg (by omega),zero_add,g i h d,sub_self]
  have m:derivative (Polynomial.X^32:F[X][X])=0:=by
    rw[show (32:ℕ)=16+16 by decide,pow_add,derivative_mul,mul_comm]
    exact CharTwo.add_self_eq_zero _
  have q:l.derivative=C (l.coeff 1):=by
    have k:=congrArg (fun t:F[X][X]=>t.coeff 1) (bz5 c)
    simp only[aQ3,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at k
    exact k
  obtain⟨v,hv⟩:=w
  have e:=congrArg (fun t:F[X][X]=>t.derivative) hv
  change derivative (LS p-(C p+l.map C*C r))=derivative (Polynomial.X^32*v) at e
  have o:(LS p).derivative=LS p.derivative:=by rw[LS,LS,<-taylor_derivative,derivative_map]
  have s:p.derivative=C (l.coeff 1)*r:=by
    have h:=g 1 (by decide) (by decide)
    rw[aQ3,hasseDeriv_one] at h
    exact h
  rw[derivative_sub,o,s,aZC,derivative_add,derivative_C,zero_add,derivative_mul,
    derivative_C,mul_zero,add_zero,derivative_map,q,Polynomial.map_C,derivative_mul,
    m,zero_mul,zero_add] at e
  have x (u:F):LS (C u)=C (C u):=by rw[LS,Polynomial.map_C,taylor_C]
  rw[x] at e
  have z:a5F r:=by
    intro i f d
    have h:=congrArg (fun t:F[X][X]=>t.coeff i) e
    rw[coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C,if_neg (by omega),mul_zero,
       sub_zero,coeff_X_pow_mul',if_neg (by omega)] at h
    exact(mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr j)
  obtain⟨b,hb⟩:=dxi r z
  have A:a5F (p+l*b^32):=by
    obtain⟨u,hu⟩:=bY2 b
    intro i f d
    rw[bz4,aZC l (b^32),bz5 c,hu,mul_add,coeff_add,coeff_add,g i f d,hb]
    rw[coeff_mul_C,coeff_add,coeff_map,coeff_C,if_neg (by omega),add_zero]
    rw[mul_left_comm _ (Polynomial.X^32),coeff_X_pow_mul',if_neg (by omega),add_zero]
    exact CharTwo.add_self_eq_zero _
  obtain⟨a,ha⟩:=dxi _ A
  refine⟨a,b,?_⟩
  change p=_
  rw[<-ha,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
end
section
set_option maxHeartbeats 2600000
variable {P Q y l D U T:F[X]}
private lemma ipP(y P:F[X])(c:0<P.natDegree)(i:ℕ):
    ((y.map C*LS P).coeff i-C (y.coeff i)*P).natDegree < P.natDegree:=by
  have a:(y.map C*LS P).coeff i-C (y.coeff i)*P=(y.map C*(LS P-C P)).coeff i:=by
    rw[mul_sub,coeff_sub,coeff_mul_C,coeff_map]
  rw[a,coeff_mul]
  have b:(∑ x∈Finset.antidiagonal i,(y.map C).coeff x.1*(LS P-C P).coeff x.2).natDegree<=P.natDegree-1:=by
    apply natDegree_sum_le_of_forall_le
    rintro⟨j,k⟩ _
    change ((y.map C).coeff j*(LS P-C P).coeff k).natDegree<=_
    rw[coeff_map,coeff_sub,coeff_C]
    apply natDegree_mul_le.trans
    rw[natDegree_C,zero_add]
    split
    ·subst k
     rw[bcc,sub_self,natDegree_zero]
     omega
    rw[sub_zero,aQ3]
    exact(natDegree_hasseDeriv_le _ _).trans (by omega)
  exact b.trans_lt (by omega)
private lemma itA(a:agF y)(b:0<P.natDegree)
  (p0:P=U*T)(d:U≠0)(c:T≠0)(e:Q=U*D+y*P)
  (f:D.natDegree<T.natDegree+8)(i:ℕ)(j:8<=i):
  ((LS Q).coeff i-y*(LS P).coeff i-C (y.coeff i)*P).natDegree<P.natDegree:=by
 have h:((LS (U*D)).coeff i).natDegree<P.natDegree:=by
  rw[aQ3,p0,natDegree_mul d c]
  refine(natDegree_hasseDeriv_le _ _).trans_lt ?_
  have g:=natDegree_mul_le (p:=U) (q:=D)
  rw[p0,natDegree_mul d c] at b
  omega
 rw[e,bz4,aZC y P,bz5 a,add_mul,coeff_add,coeff_add,coeff_C_mul,
   <-add_assoc,add_sub_cancel_right,add_sub_assoc]
 exact(natDegree_add_le _ _).trans_lt (max_lt h (ipP y P b i))
private lemma ey2(a:agF y)(c:0<P.natDegree)
  (p0:P=U*T)(q:U≠0)(p:T≠0)(o:Q=U*D+y*P)
  (d:D.natDegree<T.natDegree+8)
  (m:y.coeff 8*l.coeff 16≠y.coeff 16*l.coeff 8)
  (e:C (l.coeff 16)*(LS P).coeff 8=C (l.coeff 8)*(LS P).coeff 16)
  (f:C (l.coeff 16)*(LS Q).coeff 8=C (l.coeff 8)*(LS Q).coeff 16):False:=by
 let R (i:ℕ):=(LS Q).coeff i-y*(LS P).coeff i-C (y.coeff i)*P
 have h (i j:ℕ)(hi:8<=i):(C (l.coeff j)*R i).natDegree<P.natDegree:=by
  apply natDegree_mul_le.trans_lt
  rw[natDegree_C,zero_add]
  exact itA a c p0 q p o d i hi
 have g:C (l.coeff 8)*R 16-C (l.coeff 16)*R 8=
   C (y.coeff 8*l.coeff 16-y.coeff 16*l.coeff 8)*P:=by
  dsimp only[R]
  rw[map_sub,map_mul,map_mul]
  linear_combination y*e-f
 have b:=(natDegree_sub_le _ _).trans_lt (max_lt (h 16 8 (by decide)) (h 8 16 (by decide)))
 have n:P≠0:=by intro k;rw[k,natDegree_zero] at c;omega
 rw[g,natDegree_mul (C_ne_zero.mpr (sub_ne_zero.mpr m)) n,natDegree_C] at b
 omega
end
private lemma dNQ{e J U l p G A B:F[X]}(jj:J=G*A)(c:U=G*B)
   (uu:U=l*e^32+p^32)(b:agF l)(j:G≠0)(i:ℕ)(d:i<32)
   :(ajy J e B).coeff i-e^33*(line l A).coeff i=G*(ajy A (e*B) 1).coeff i:=by
 obtain⟨q,eq⟩:=eqI e p U l uu b
 have a:LS J*LS B=LS U*LS A:=by rw[c,jj,aZC,aZC];ring
 let t:=C (e*B)*LS A-C A*LS (e*B)
 have f:ajy J e B-C (e^33)*line l A =
    C G*t+Polynomial.X^32*(C e*q*LS A):=by
  unfold t ajy line
  rw[sub_mul,mul_assoc (C e),a,eq,c,jj,map_mul,map_mul,map_mul,aZC]
  simp only[map_pow]
  ring
 have h:=congrArg (fun v:F[X][X]=>v.coeff i) f
 have g:t=ajy A (e*B) 1:=by simp[ajy,LS,t]
 rw[g] at h
 simpa only[coeff_sub,coeff_C_mul,coeff_add,coeff_X_pow_mul',if_neg (not_le_of_gt d),add_zero] using h
private lemma fQ3{e J U l p G A B:F[X]}(jj:J=G*A)(f:U=G*B)
  (uu:U=l*e^32+p^32)(a:agF l)(b:G≠0)(i:ℕ)(g:i<32)
  (d:(ajy J e B).coeff i=e^33*(line l A).coeff i):
  (e*B)*(LS A).coeff i=A*(LS (e*B)).coeff i:=by
 have h:=dNQ jj f uu a b i g
 rw[d,sub_self] at h
 have c:=(mul_eq_zero.mp h.symm).resolve_left b
 simp only[ajy,show LS (1:F[X])=1 by simp[LS],mul_one,coeff_sub,coeff_C_mul] at c
 exact sub_eq_zero.mp c
private lemma gN3{h:F[X]}(a:agF h):h.derivative.natDegree=0:=by
 have b:=congrArg (fun t:F[X][X]=>t.coeff 1) (bz5 a)
 simp only[aQ3,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at b
 rw[b,natDegree_C]
private lemma iH1(J e h p:F[X])(c:J=h*e+p)(a:agF h)(j:e.natDegree<p.natDegree):
 (J*e).derivative.natDegree<e.natDegree+p.natDegree:=by
 have d:(J*e).derivative=h.derivative*e^2+(p*e).derivative:=by
  rw[c,add_mul,mul_assoc,<-pow_two,derivative_add,derivative_mul,derivative_pow]
  simp[CharTwo.two_eq_zero]
 rw[d]
 refine natDegree_add_le _ _ |>.trans_lt (max_lt ?_ ?_)
 ·apply natDegree_mul_le.trans_lt
  rw[gN3 a,natDegree_pow];omega
 have f:=natDegree_mul_le (p:=p) (q:=e)
 by_cases b:(p*e).natDegree=0
 ·rw[derivative_of_natDegree_zero b,natDegree_zero];omega
 have g:=natDegree_derivative_lt b
 omega
private lemma i8x{S:Source F}{h l p G A B:F[X]}(f:Frame S 32 65536 h l p)
 (n:l.coeff 1≠0)(jj:S.J=G*A)(m:S.U=G*B)
 (u:IsCoprime A B)(a:G≠0)(g:A≠0)(v:B≠0)(M:(S.J*S.e).derivative≠0)
 (b:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
 (hi:S.U.natDegree+S.e.natDegree<=65350)
 (O:30*A.natDegree<=31*(S.J*S.e).derivative.natDegree)
 (T:(S.J*S.e).derivative.natDegree<=S.e.natDegree+max S.e.natDegree p.natDegree):
 ∀ i:ℕ,i<32->(ajy S.J S.e B).coeff i=S.e^33*(line l A).coeff i:=by
 have R:S.U.natDegree=G.natDegree+B.natDegree:=by rw[m,natDegree_mul a v]
 have jd:=f.jd
 rw[jj,natDegree_mul a g] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have s:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have y:=dC2 _ _ _ _ _ _ _ _ _ jj m s f.low f.ej f.high a g u M n b
 have k:=dNQ jj m s f.low a
 have j:=bOZ f.low
 have r (i:ℕ)(hi:i<32):
   (ajy A (S.e*B) 1).coeff i*(line l A).coeff 1 =
   (ajy A (S.e*B) 1).coeff 1*(line l A).coeff i:=by
  apply mul_left_cancel₀ a
  rw[<-mul_assoc,<-mul_assoc,<-k i hi,<-k 1 (by decide),sub_mul,sub_mul,y i hi]
  ring
 have I:(A*(S.e*B)).derivative=0:=by
  by_contra o
  have c:=charge l A (A*(S.e*B)) g o (dvd_mul_right _ _) j n (by
   intro i lt
   have t:=r i (by omega)
   rw[bmE _ _ j,a2f,mul_one] at t
   rw[<-t,mul_comm _ (C _*A)]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d:=k 1 (by decide)
  rw[a2f,a2f,mul_one,bmE _ _ j] at d
  have H:=natDegree_sub_le ((S.J*S.e).derivative*B) (S.e^33*(C (l.coeff 1)*A))
  rw[d,natDegree_mul a o] at H
  have Q:=natDegree_mul_le (p:=(S.J*S.e).derivative) (q:=B)
  have x:=natDegree_mul_le (p:=S.e^33) (q:=C (l.coeff 1)*A)
  rw[natDegree_pow] at x
  have w:=natDegree_mul_le (p:=C (l.coeff 1)) (q:=A)
  rw[natDegree_C] at w
  have lt:S.e.natDegree<p.natDegree:=by omega
  have P:=iH1 _ _ _ _ f.ej f.high lt
  have N:S.e.natDegree<=1917:=by
   by_contra! h
   have D:p.natDegree<=1982:=by omega
   omega
  by_cases hi:S.e.natDegree<1900
  ·omega
  have D:p.natDegree<=1982:=by omega
  omega
 intro i lt
 have t:=r i lt
 rw[a2f,I,zero_mul,zero_mul,bmE _ _ j] at t
 have z:=(mul_eq_zero.mp t).resolve_right (mul_ne_zero (C_ne_zero.mpr n) g)
 have d:=k i lt
 rw[z,mul_zero] at d
 exact sub_eq_zero.mp d
private lemma fTi(b c:F[X]):
 (LS (b^32*c)).coeff 32=b^32*(LS c).coeff 32+(b.derivative)^32*c:=by
 obtain⟨q,hq⟩:=bY2 b
 have a:(LS (b^32)).coeff 32=(b.derivative)^32:=by
  have d:(LS b^(2^5)).coeff (1*2^5)=(LS b).coeff 1^(2^5):=by
   rw[<-map_iterateFrobenius_expand 2,coeff_map,coeff_expand_mul (by positivity),iterateFrobenius_def]
  rw[eyD]
  rw[aQ3,hasseDeriv_one] at d
  exact d
 rw[hq,coeff_add,coeff_X_pow_mul',coeff_C,if_neg (by decide),if_pos le_rfl,Nat.sub_self,zero_add] at a
 rw[aZC,hq,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
  coeff_mul]
 simp[a,bcc]
private lemma iKB{H h e p J A B:F[X]}(a:agF h)(v:J=h*e+p)
 (s:H.derivative.natDegree=0)(c:e.natDegree=0)(db:B.natDegree=0)(o:A≠0)
 (w:e≠0)(m:p.natDegree=2016)(r:A.natDegree=1024)
 (b:(J*e).derivative.natDegree=1024)
 (D:(H^32*(e*B)+p^32*A).natDegree=2016):False:=by
 have l:p.derivative.natDegree=1024:=by
  have k:e.derivative=0:=derivative_of_natDegree_zero c
  rw[v,derivative_mul,k,mul_zero,add_zero,derivative_add,derivative_mul,
    k,mul_zero,add_zero] at b
  have d:h.derivative*e+p.derivative≠0:=by intro z;rw[z,zero_mul,natDegree_zero] at b;omega
  rw[natDegree_mul d w,c,add_zero] at b
  have t:=natDegree_mul_le (p:=h.derivative) (q:=e)
  rw[gN3 a,c] at t
  have C:(h.derivative*e).natDegree≠p.derivative.natDegree:=by
   have g:=natDegree_add_le (h.derivative*e) (p.derivative)
   omega
  rw[A73.aJ9 C] at b
  omega
 have u:(e*B).natDegree=0:=by have:=natDegree_mul_le (p:=e) (q:=B);omega
 have G:(LS (e*B)).coeff 32=0:=by rw[aQ3,hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega)]
 have j:=Small.bWc (H^32*(e*B)+p^32*A) 32
 rw[D,bz4,coeff_add,fTi,fTi,G,mul_zero,zero_add] at j
 have I:((H.derivative)^32*(e*B)).natDegree=0:=by
  have y:=natDegree_mul_le (p:=H.derivative^32) (q:=e*B)
  rw[natDegree_pow,s,u] at y
  omega
 have M:((p.derivative)^32*A).natDegree=33792:=by
  have f:p.derivative≠0:=by intro z;rw[z,natDegree_zero] at l;omega
  rw[natDegree_mul (pow_ne_zero _ f) o,natDegree_pow,l,r]
 have N:(p^32*(LS A).coeff 32).natDegree=0\/64512<=(p^32*(LS A).coeff 32).natDegree:=by
  by_cases z:(LS A).coeff 32=0
  ·left;rw[z,mul_zero,natDegree_zero]
  have f:p≠0:=by intro n;rw[n,natDegree_zero] at m;omega
  right
  rw[natDegree_mul (pow_ne_zero _ f) z,natDegree_pow,m]
  omega
 have x:=A73.aJ9 (p:=p^32*(LS A).coeff 32) (q:=p.derivative^32*A) (by omega)
 rw[A73.aJ9 (by omega),x] at j
 omega
private lemma ioU{S:Source F}{h l p G A B:F[X]}(f:Frame S 32 65536 h l p)
    (I:l.coeff 1≠0)(x:l.natDegree=16)(hs:∃y H:F[X],h=y+H^32/\y.natDegree=16/\H.derivative.natDegree=0)
    (jj:S.J=G*A)(k:S.U=G*B)(q:IsCoprime A B)(o:G≠0)(b:A≠0)(c:B≠0)
    (P:(S.J*S.e).derivative≠0)
    (j:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
    (a:S.U.natDegree+S.e.natDegree<=65350)
    (Q:30*A.natDegree<=31*(S.J*S.e).derivative.natDegree)
    (wd:(S.J*S.e).derivative.natDegree<=S.e.natDegree+max S.e.natDegree p.natDegree):False:=by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[k,natDegree_mul o c]
 have jd:=f.jd
 rw[jj,natDegree_mul o b] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have O:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have D:=i8x f I jj k q o b c P j a Q wd
 have d:=D 1 (by decide)
 rw[a2f,bmE _ _ (bOZ f.low)] at d
 have u:IsCoprime B S.e:=
  (f.redU.of_isCoprime_of_dvd_left (show B∣S.U by rw[k];exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
    (by rw[f.len];exact dvd_pow_self _ (by decide))
 have dv:B∣C (l.coeff 1):=by
  apply q.symm.dvd_of_dvd_mul_right
  apply(show IsCoprime B (S.e^33) from u.pow_right).dvd_of_dvd_mul_left
  rw[<-d]
  exact dvd_mul_left _ _
 have s:C (l.coeff 1)≠0:=C_ne_zero.mpr I
 have n:B.natDegree=0:=by
  have g:=natDegree_le_of_dvd dv s
  rw[natDegree_C] at g
  omega
 have w:IsCoprime A (S.e*B):=
   (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right q
 have m (i:ℕ)(a:i<32):=fQ3 jj k O f.low o i a (D i a)
 have M:=dvh w (fun i _ a=>m i a)
 have N:=dvh w.symm (fun i _ a=>(m i a).symm)
 have ma:=M.bR0
 have mt:=N.bR0
 rw[natDegree_mul f.en c] at mt
 have v:=congrArg natDegree d
 rw[natDegree_mul P c,natDegree_mul (pow_ne_zero _ f.en) (mul_ne_zero s b),natDegree_pow,natDegree_mul s b,natDegree_C,n] at v
 have ey:S.e.natDegree=0\/S.e.natDegree=32:=by omega
 obtain⟨y,H,hh,dy,dh⟩:=hs
 have r:=((cQi H).mul N).add ((cQi p).mul M)
 have md:=r.bR0
 have je:(y+H^32)*S.e*B+p*B=l*S.e^32*A+p^32*A:=by
  have t:S.J*B=S.U*A:=by rw[jj,k];ring
  rw[f.ej,hh,O,add_mul,add_mul _ _ A] at t
  exact t
 have de:H^32*(S.e*B)+p^32*A=p*B+(l*(S.e^32*A)+y*(S.e*B)):=by
  linear_combination je+(p^32*A-p*B-y*(S.e*B))*CharTwo.two_eq_zero (R:=F[X])
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at top;omega
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at x;omega
 have yn:y≠0:=by intro z;rw[z,natDegree_zero] at dy;omega
 have lp:(l*(S.e^32*A)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[natDegree_mul ln (mul_ne_zero (pow_ne_zero _ f.en) b),natDegree_mul (pow_ne_zero _ f.en) b,
   natDegree_pow,x];omega
 have yp:(y*(S.e*B)).natDegree=16+S.e.natDegree:=by
  rw[natDegree_mul yn (mul_ne_zero f.en c),natDegree_mul f.en c,n,dy];omega
 have T:(l*(S.e^32*A)+y*(S.e*B)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[A73.aJ9 (by omega),lp,yp];omega
 have V:(p*B).natDegree=p.natDegree:=by rw[natDegree_mul pn c,n,add_zero]
 have W:(H^32*(S.e*B)+p^32*A).natDegree=max p.natDegree (16+32*S.e.natDegree+A.natDegree):=by
  rw[de,A73.aJ9 (by omega),V,T]
 rw[W] at md
 have ee:S.e.natDegree=0:=by omega
 exact iKB f.high f.ej dh ee n b f.en (by omega) (by omega) (by omega) (by omega)
lemma luS{S:Source F}{h l p:F[X]}(f:Frame S 32 65536 h l p)
    (j:(S.J*S.e).derivative≠0)(d:l.coeff 1≠0)
    (o:l.natDegree=16)(s:∃y H:F[X],h=y+H^32/\y.natDegree=16/\H.derivative.natDegree=0)
    (q:S.U.natDegree+S.e.natDegree<=65350):Pb S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 obtain⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=ds9 S.J S.U f.jn
 have b:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have c:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have w:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn c]
 have jd:=f.jd
 rw[jj,natDegree_mul gn b] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 refine⟨1,by decide,G,gn,?_,?_⟩
 ·by_contra v
  have u:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
  have a:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
  have k:=common S.J S.e S.U h l p G A B jj gg u f.low f.ej f.high gn b ab j d a
  have g:=fw6 S.J S.e 1 h p f.ej f.high 1
  rw[a2f,mul_one,natDegree_one,add_zero] at g
  exact ioU f d o s jj gg ab gn b c j a q k g
 intro R _ _ σ x y nil r t _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[r,t,zero_mul,zero_mul,add_zero]
section
set_option maxHeartbeats 3600000
variable {A P l V z T D:F[X]}
private lemma esS(a b:F[X])(c:A≠0):
  ∃ d V T D i j k:F[X],d≠0/\A=d*V/\b=d*T/\a=d*D /\
   V*i+T*j+D*k=1:=by
 obtain⟨g,v,t,x,y,gn,ha,hb,_,hg⟩:=ds9 A b c
 obtain⟨d,r,q,m,n,dn,hr,hq,_,hd⟩:=ds9 g a gn
 refine⟨d,r*v,r*t,q,x*m,y*m,n,dn,by rw[ha,hr,mul_assoc],by rw[hb,hr,mul_assoc],hq,?_⟩
 rw[ha,hb] at hg
 rw[hg,hq] at hd
 apply mul_left_cancel₀ dn
 rw[hr] at hd
 linear_combination -hd
private lemma iqn(c:V^32=A*z)(b:l*T^32+D^32=P*z)
    (i j k:F[X])(a:V*i+T*j+D*k=1):IsCoprime z T:=by
  have h:V^32*i^32+T^32*j^32+D^32*k^32=1:=by
    have t:=congrArg (fun w:F[X]=>w^32) a
    rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2,
       mul_pow,mul_pow,mul_pow,one_pow] at t
    exact t
  rw[c,show D^32=P*z-l*T^32 by linear_combination b] at h
  refine⟨A*i^32+P*k^32,T^31*(j^32-l*k^32),?_⟩
  linear_combination h
private lemma dxm(b:agF l)(e:l*T^32+D^32=P*z):
  (P*z).derivative=C (l.coeff 1)*T^32:=by
 have a (x:F[X]):(x^32).derivative=0:=by
  rw[show (32:ℕ)=16+16 by decide,pow_add,derivative_mul,mul_comm]
  exact CharTwo.add_self_eq_zero _
 have d:l.derivative=C (l.coeff 1):=by
  have c:=congrArg (fun t:F[X][X]=>t.coeff 1) (bz5 b)
  simp only[aQ3,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at c
  exact c
 rw[<-e,derivative_add,derivative_mul,d,a,a,mul_zero,add_zero,add_zero]
private lemma itr(a:agF l)(g:l.coeff 1≠0)(h:V^32=A*z)
  (f:l*T^32+D^32=P*z)(e:IsCoprime z T):z∣V:=by
 have d:IsCoprime z (C (l.coeff 1)):=by
  refine⟨0,C ((l.coeff 1)⁻¹),?_⟩
  rw[zero_mul,zero_add,<-map_mul,inv_mul_cancel₀ g,map_one]
 have c:IsCoprime z (P*z).derivative:=by
  rw[dxm a f]
  exact d.mul_right e.pow_right
 rw[derivative_mul] at c
 have b:z.Separable:=by
  rw[separable_def]
  exact c.of_mul_add_right_right.of_mul_right_right
 apply(b.squarefree.dvd_pow_iff_dvd (by decide:(32:ℕ)≠0)).mp
 rw[h]
 exact dvd_mul_left _ _
private lemma iOE(c:agF l)(p:l.coeff 1≠0)(e:A≠0)
    (o:IsCoprime A P)(a b:F[X])(raw:P*A^31=l*b^32+a^32):
    ∃ z S T D:F[X],z≠0/\S≠0/\z*S∣A/\(z*S)^32=A*z /\
       l*T^32+D^32=P*z/\IsCoprime z T:=by
  obtain⟨d,V,T,D,i,j,k,dn,ha,hb,hc,bez⟩:=esS a b e
  have n:V≠0:=by intro h;rw[ha,h,mul_zero] at e;contradiction
  have h:P*V^32=A*(l*T^32+D^32):=by
    apply mul_left_cancel₀ (pow_ne_zero 32 dn)
    calc
      _=A*(P*A^31):=by rw[ha];ring
      _=_:=by rw[raw,hb,hc];ring
  obtain⟨z,vv⟩:=o.dvd_of_dvd_mul_left (show A∣P*V^32 by rw[h];exact dvd_mul_right _ _)
  have r:z≠0:=by intro g;rw[g,mul_zero] at vv;exact pow_ne_zero _ n vv
  have f:l*T^32+D^32=P*z:=by
    apply mul_left_cancel₀ e
    rw[<-h,vv,mul_left_comm]
  have m:=iqn vv f i j k bez
  obtain⟨S,vs⟩:=itr c p vv f m
  have q:S≠0:=by intro g;rw[g,mul_zero] at vs;exact n vs
  exact⟨z,S,T,D,r,q,by rw[<-vs,ha];exact dvd_mul_left _ _,by rw[<-vs,vv],f,m⟩
end
section
set_option maxHeartbeats 2200000
variable {P Q l K U T:F[X]}
private lemma f9U(p q:F[X]):
  hasseDeriv 2 (p*q)=p*hasseDeriv 2 q+derivative p*derivative q+hasseDeriv 2 p*q:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp[Finset.sum_range_succ]
private lemma i1q(g:l.coeff 1≠0)(p0:P=U*T)(f:Q=U*K)
  (c:C (l.coeff 1)*(LS P).coeff 2=C (l.coeff 2)*P.derivative)
  (d:C (l.coeff 1)*(LS Q).coeff 2=C (l.coeff 2)*Q.derivative):
  U∣C (l.coeff 1)*(P.derivative*(K*T).derivative):=by
 rw[p0,aQ3,f9U,derivative_mul] at c
 rw[f,aQ3,f9U,derivative_mul] at d
 let W:=K.derivative*T-T.derivative*K
 have e:(K*T).derivative=W:=by
  dsimp only[W]
  rw[derivative_mul]
  linear_combination (K*T.derivative)*CharTwo.two_eq_zero (R:=F[X])
 have a:U∣C (l.coeff 1)*U.derivative*W:=by
  refine⟨C (l.coeff 2)*W-C (l.coeff 1)*(T*hasseDeriv 2 K-K*hasseDeriv 2 T),?_⟩
  dsimp only[W]
  linear_combination T*d-K*c
 obtain⟨b,hb⟩:=a
 refine⟨T*b+C (l.coeff 1)*T.derivative*W,?_⟩
 rw[e,p0,derivative_mul]
 linear_combination T*hb
private lemma fJH(p:F[X]):p.derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero]
  rcases Nat.mod_two_eq_zero_or_one n with a | b
  ·have h:((n+1+1:ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]
  ·have h:((n+1:ℕ):F)=0:=(CharP.cast_eq_zero_iff F 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]
private lemma iiA{B S H:F[X]}(b:B.Separable)(f:IsCoprime B S)
  (d:H.derivative=0)(a:B*S^31∣H):B*S^31*B∣H:=by
 obtain⟨V,hv⟩:=a
 have e:IsCoprime B B.derivative:=(separable_def _).mp b
 have h:B∣B.derivative*(S^31*V):=by
  rw[hv,mul_assoc,derivative_mul] at d
  exact⟨-(S^31*V).derivative,by linear_combination d⟩
 have g:IsCoprime B (S^31):=f.pow_right
 obtain⟨c,hc⟩:=g.dvd_of_dvd_mul_left (e.dvd_of_dvd_mul_left h)
 exact⟨c,by rw[hv,hc,<-mul_assoc (B*S^31) B c]⟩
private lemma iYW{B S:F[X]}(o:U≠0)(g:B≠0)(p:U=B*S^31)
  (d:B.Separable)(h:IsCoprime B S)(a:l.coeff 1≠0)(p0:P=U*T)(n:Q=U*K)
  (k:C (l.coeff 1)*(LS P).coeff 2=C (l.coeff 2)*P.derivative)
  (m:C (l.coeff 1)*(LS Q).coeff 2=C (l.coeff 2)*Q.derivative)
  (c:P.derivative≠0)(e:(K*T).derivative≠0)
  (q:P.derivative.natDegree+K.natDegree+T.natDegree<U.natDegree+B.natDegree):False:=by
 have j:U*B∣C (l.coeff 1)*(P.derivative*(K*T).derivative):=by
  have w:=i1q a p0 n k m
  rw[p] at w ⊢
  refine iiA d h ?_ w
  rw[derivative_mul,derivative_C,zero_mul,zero_add,derivative_mul (f:=P.derivative),
    fJH,fJH,zero_mul,mul_zero,add_zero,mul_zero]
 have b:=natDegree_le_of_dvd j (mul_ne_zero (C_ne_zero.mpr a) (mul_ne_zero c e))
 rw[natDegree_mul o g,natDegree_mul (C_ne_zero.mpr a) (mul_ne_zero c e),natDegree_C,
   natDegree_mul c e] at b
 have r:=(natDegree_derivative_le (K*T)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 omega
private lemma itn{J e K T H d:F[X]}
  (j:J*T=H^32*(e*T)+e*K+d)
  (l:T≠0)(m:(J*e).derivative≠0)
  (r:d.natDegree+e.natDegree<(J*e).derivative.natDegree):
  (K*T).derivative≠0:=by
 intro h
 have g:(J*e).derivative*T^2=(d*(e*T)).derivative:=by
  have k:J*e*T^2=H^32*(e*T)^2+e^2*(K*T)+d*(e*T):=by
   linear_combination (e*T)*j
  have a (p:F[X]):(p^2).derivative=0:=by
   rw[pow_two,derivative_mul,mul_comm]
   exact CharTwo.add_self_eq_zero _
  have b:=congrArg derivative k
  rw[derivative_mul,a,mul_zero,add_zero,derivative_add,derivative_add,
    derivative_mul (f:=H^32),A73.u0E,a,zero_mul,mul_zero,add_zero,derivative_mul (f:=e^2),a,h,
    zero_mul,mul_zero,add_zero,zero_add,zero_add] at b
  exact b
 have c:=(natDegree_derivative_le (d*(e*T))).trans (Nat.sub_le _ _)
 rw[<-g,natDegree_mul m (pow_ne_zero _ l),natDegree_pow] at c
 have n:=c.trans natDegree_mul_le
 have o:=natDegree_mul_le (p:=e) (q:=T)
 omega
end
section
set_option maxHeartbeats 3600000
variable {l P Q S T D U B E N:F[X]}
private lemma fS1(a:F[X]):(a^30).derivative=0:=by
 rw[show (30:ℕ)=15+15 by decide,pow_add,derivative_mul,mul_comm]
 exact CharTwo.add_self_eq_zero _
private lemma exQ(a:agF l)(e:S≠0)
    (f:∀ i:ℕ,i<32->(ajy P S 1).coeff i*(line l S).coeff 1=
        (ajy P S 1).coeff 1*(line l S).coeff i):
    ∀ i:ℕ,0 < i->i<32->C (l.coeff 1)*(LS (P*S^31)).coeff i=
        C (l.coeff i)*(P*S^31).derivative:=by
  have b:(P*S^31).derivative=(P*S).derivative*S^30:=by
    rw[show P*S^31=P*S*S^30 by ring,derivative_mul,fS1,mul_zero,add_zero]
  intro i c d
  rw[b]
  exact fJD a e f i c d
private lemma fNR(b:l.coeff 1≠0)
    (a:∀ i:ℕ,0 < i->i<32->C (l.coeff 1)*(LS P).coeff i=C (l.coeff i)*P.derivative):
    C (l.coeff 16)*(LS P).coeff 8=C (l.coeff 8)*(LS P).coeff 16:=by
  apply mul_left_cancel₀ (C_ne_zero.mpr b)
  rw[mul_left_comm,a 8 (by decide) (by decide),mul_left_comm (C (l.coeff 1)),
      a 16 (by decide) (by decide),mul_left_comm]
private lemma iAJ[PerfectRing F 2](c:agF l)(e:l.natDegree=16)(j:l.coeff 1≠0)
    (m:S≠0)
    (n:∀ i:ℕ,i<32->(ajy P S 1).coeff i*(line l S).coeff 1=
        (ajy P S 1).coeff 1*(line l S).coeff i):
    (P*S^31).natDegree%32=0\/(P*S^31).natDegree%32=16:=by
  obtain⟨a,b,h⟩:=fIt c j m n
  by_cases d:b=0
  ·left
   rw[h,d,zero_pow (by decide:(32:ℕ)≠0),mul_zero,zero_add,natDegree_pow]
   omega
  have k:l≠0:=by intro g;rw[g,natDegree_zero] at e;omega
  have f:(l*b^32).natDegree=16+32*b.natDegree:=by
    rw[natDegree_mul k (pow_ne_zero _ d),e,natDegree_pow]
  rw[h,A73.aJ9 (by rw[f,natDegree_pow];omega),f,natDegree_pow]
  omega
private lemma iGE(a:agF l)(d:l.coeff 1≠0)
  (m:E=N^32*P+S*(l*T^32+D^32))
  (b:N.natDegree=64)(r:S≠0)(e:T≠0)(n:(P*S^31).derivative≠0):
  2048+(P*S^31).derivative.natDegree<=
    max (E.natDegree+31*S.natDegree) (32*S.natDegree+32*T.natDegree):=by
 have q:N≠0:=by intro o;rw[o,natDegree_zero] at b;omega
 have j:l.derivative=C (l.coeff 1):=by
  have c:=congrArg (fun t:F[X][X]=>t.coeff 1) (bz5 a)
  simp only[aQ3,hasseDeriv_one,coeff_add,coeff_map,coeff_C,if_neg (by decide:(1:ℕ)≠0),add_zero] at c
  exact c
 have g:N^32*(P*S^31).derivative=(E*S^31).derivative-S^32*(C (l.coeff 1)*T^32):=by
  have h:E*S^31=N^32*(P*S^31)+S^32*(l*T^32+D^32):=by rw[m];ring
  rw[h,derivative_add,derivative_mul (f:=N^32),derivative_mul (f:=S^32),
    A73.u0E,A73.u0E,derivative_add,derivative_mul (f:=l),j,A73.u0E,A73.u0E]
  ring
 have p:=natDegree_sub_le (E*S^31).derivative (S^32*(C (l.coeff 1)*T^32))
 rw[<-g,natDegree_mul (pow_ne_zero _ q) n,natDegree_pow,b,
   natDegree_mul (pow_ne_zero _ r) (mul_ne_zero (C_ne_zero.mpr d) (pow_ne_zero _ e)),
   natDegree_mul (C_ne_zero.mpr d) (pow_ne_zero _ e),natDegree_C,natDegree_pow,natDegree_pow] at p
 have k:=(natDegree_derivative_le (E*S^31)).trans ((Nat.sub_le _ _).trans natDegree_mul_le)
 rw[natDegree_pow] at k
 omega
private lemma fTd(d:l.natDegree=16)
  (j:E=N^32*P+S*(l*T^32+D^32))(e:N.natDegree=64)(p:S≠0)
  (q:T≠0)(o:P≠0)(a:E.natDegree<2048):
  2048+P.natDegree=S.natDegree+max (16+32*T.natDegree) (32*D.natDegree):=by
 have n:N≠0:=by intro c;rw[c,natDegree_zero] at e;omega
 have m:l≠0:=by intro c;rw[c,natDegree_zero] at d;omega
 have b:(l*T^32).natDegree=16+32*T.natDegree:=by
  rw[natDegree_mul m (pow_ne_zero _ q),d,natDegree_pow]
 have f:(l*T^32+D^32).natDegree=max (16+32*T.natDegree) (32*D.natDegree):=by
  rw[A73.aJ9 (by rw[b,natDegree_pow];omega),b,natDegree_pow]
 have k:l*T^32+D^32≠0:=by intro c;rw[c,natDegree_zero] at f;omega
 have g:(N^32*P).natDegree=2048+P.natDegree:=by
  rw[natDegree_mul (pow_ne_zero _ n) o,natDegree_pow,e]
 by_contra h
 rw[j,A73.aJ9 (by rw[g,natDegree_mul p k,f];exact h),g] at a
 omega
end
section
set_option maxHeartbeats 5000000
variable {D l y T B S E N K e z:F[X]}
private lemma isc(k:B.Separable)(v:IsCoprime B S)(e:agF l)(u:agF y)
    (d:l.coeff 1≠0)(w:l.natDegree=16)(dy:y.natDegree=16)(m:N.natDegree=64)
    (f:y.coeff 8*l.coeff 16≠y.coeff 16*l.coeff 8)
    (a:S≠0)(c:T≠0)(b:B≠0)
    (p:K=D+y*T)(A:(K*T).derivative≠0)
    (I:D.natDegree<=115)
    (n:E=N^32*(B*T)+S*(l*T^32+D^32))
    (J:E.natDegree<=1767)
    (G:∀ i:ℕ,i<32->(ajy (B*T) S 1).coeff i*(line l S).coeff 1=
        (ajy (B*T) S 1).coeff 1*(line l S).coeff i)
    (H:∀ i:ℕ,i<32->(ajy (B*K) S 1).coeff i*(line l S).coeff 1=
        (ajy (B*K) S 1).coeff 1*(line l S).coeff i):
    (B*T*S^31).derivative=0:=by
  by_contra j
  have x:0<(B*T*S^31).natDegree:=Nat.pos_of_ne_zero (fun h=>j (derivative_of_natDegree_zero h))
  have r:=exQ e a G
  have s:=exQ e a H
  let U:=B*S^31
  have t:U≠0:=mul_ne_zero b (pow_ne_zero _ a)
  have g:B*T*S^31=U*T:=by dsimp only[U];ring
  have q:B*K*S^31=U*K:=by dsimp only[U];ring
  by_cases C:D.natDegree<T.natDegree+8
  ·have o:B*K*S^31=U*D+y*(B*T*S^31):=by rw[q,p,g];ring
   exact ey2 u x g t c o C f (fNR d r) (fNR d s)
  have z:=fTd w n m a c (mul_ne_zero b c) (by omega)
  have o:=iGE e d n m a c j
  refine iYW t b (show U=B*S^31 from rfl) k v d g q (r 2 (by decide) (by decide)) (s 2 (by decide) (by decide)) j A ?_
  have M:K.natDegree<=max D.natDegree (y.natDegree+T.natDegree):=by
    rw[p]
    exact(natDegree_add_le _ _).trans (max_le_max le_rfl natDegree_mul_le)
  rw[natDegree_mul b c] at z
  have O:U.natDegree=B.natDegree+31*S.natDegree:=by
    dsimp only[U]
    rw[natDegree_mul b (pow_ne_zero _ a),natDegree_pow]
  omega
private lemma ioH(a:IsCoprime B e)(d:IsCoprime B S)(f:IsCoprime B z)
    (b:B.Separable)(zero:(B*T*S^31).derivative=0)
    (m:(e*B*z).derivative=C (l.coeff 1)*T^32):B.natDegree=0:=by
  have c:IsCoprime B B.derivative:=(separable_def _).mp b
  have k:IsCoprime B T:=by
    have g:IsCoprime B (C (l.coeff 1)*T^32):=by
      rw[<-m,show e*B*z=B*(e*z) by ring,derivative_mul]
      obtain⟨i,j,h⟩:=c.mul_right (a.mul_right f)
      refine⟨i-j*(e*z).derivative,j,?_⟩
      linear_combination h
    exact(IsCoprime.pow_right_iff (by decide:0 < (32:ℕ))).mp g.of_mul_right_right
  have n:B∣B.derivative*(T*S^31):=by
    rw[mul_assoc,derivative_mul] at zero
    exact⟨-(T*S^31).derivative,by linear_combination zero⟩
  exact natDegree_eq_zero_of_isUnit (c.isUnit_of_dvd
    ((k.mul_right d.pow_right).dvd_of_dvd_mul_right n))
private lemma ihH[PerfectRing F 2](j:agF l)(r:l.coeff 1≠0)
    (k:l.natDegree=16)(dy:y.natDegree=16)(v:N.natDegree=64)
    (b:S≠0)(e:T≠0)(c:B≠0)
    (x:K=D+y*T)
    (H:S.natDegree<=132)(db:B.natDegree=0)(u:E.natDegree<=max 84 (16+T.natDegree))
    (m:E=N^32*(B*T)+S*(l*T^32+D^32))(J:T.natDegree<=115)
    (C:∀ i:ℕ,i<32->(ajy (B*K) S 1).coeff i*(line l S).coeff 1=
        (ajy (B*K) S 1).coeff 1*(line l S).coeff i)
    (zero:(B*T*S^31).derivative=0):
    S.natDegree=0/\T.natDegree=0/\D.natDegree=64:=by
  have s:(B*T*S).derivative=0:=by
    rw[show B*T*S^31=(B*T*S)*S^30 by ring,derivative_mul,fS1,mul_zero,add_zero] at zero
    exact(mul_eq_zero.mp zero).resolve_right (pow_ne_zero _ b)
  have a:=izK rfl j m r b e s
  have h:=fTd k m v b e (mul_ne_zero c e) (by omega)
  rw[natDegree_mul c e] at h
  have n:K.natDegree=D.natDegree:=by
    have G:=natDegree_mul_le (p:=y) (q:=T)
    rw[x,natDegree_add_eq_left_of_natDegree_lt (by omega)]
  have o:K≠0:=by intro w;rw[w,natDegree_zero] at n;omega
  have d:=iAJ j k r b C
  rw[natDegree_mul (mul_ne_zero c o) (pow_ne_zero _ b),natDegree_mul c o,natDegree_pow,n] at d
  have A:T.natDegree=0\/T.natDegree=1\/T.natDegree=2:=by omega
  have t:D.natDegree=62\/D.natDegree=63\/D.natDegree=64:=by omega
  have I:2048+T.natDegree=S.natDegree+32*D.natDegree:=by omega
  have z:S.natDegree=2048+T.natDegree-32*D.natDegree:=by omega
  rw[db,zero_add,z] at d
  clear h a u
  rcases A with g|g|g<;>rcases t with f|f|f<;>
    rw[g,f] at d<;>norm_num at d<;>omega
end
section
set_option maxHeartbeats 3600000
open ProximityPrize.SubmissionBinaryLower.dAe
private def cvx(a b c d f g x y z:F):F:=
 a*(f*z-g*y)-b*(d*z-g*x)+c*(d*y-f*x)
private lemma cP5(η:BF64 →+* F)(a b c d f g x y z:BF64):
  cvx (η a) (η b) (η c) (η d) (η f) (η g) (η x) (η y) (η z)=η (det a b c d f g x y z):=by
 simp only[cvx,det,CharTwo.sub_eq_add,map_add,map_mul]
private lemma iyR(η:BF64 →+* F):
  η a1*η b2≠η a2*η b1:=by
 intro h
 have a:=congrArg η i6f
 rw[map_add,map_mul,map_mul,mul_comm (η b1),h,CharTwo.add_self_eq_zero] at a
 exact((map_ne_zero_iff η η.injective).mpr flags.1) a.symm
private lemma iFB(η:BF64 →+* F){t u v:F}(b:t≠0)
  (h0:t*η a0+u*η b0+v*η c0=0)
  (h1:t*η a1+u*η b1+v*η c1=0)
  (h2:t*η a2+u*η b2+v*η c2=0):False:=by
 have a:t*cvx (η a0) (η b0) (η c0) (η a1) (η b1) (η c1) (η a2) (η b2) (η c2)=0:=by
  unfold cvx
  linear_combination (η b1*η c2-η b2*η c1)*h0+(η b2*η c0-η b0*η c2)*h1 +
   (η b0*η c1-η b1*η c0)*h2
 rw[cP5,f9b] at a
 exact mul_ne_zero b ((map_ne_zero_iff η η.injective).mpr flags.2.1) a
private lemma iFC(η:BF64 →+* F){u v:F}
  (h0:η d0=u*η a0+u^33*η b0+v*η c0)
  (h1:η d1=u*η a1+u^33*η b1+v*η c1)
  (h2:η d2=u*η a2+u^33*η b2+v*η c2):False:=by
 let w:=η (e 7809581810461514349)
 have a:η (det a0 b0 c0 a1 b1 c1 a2 b2 c2)=w:=congrArg η f9b
 have b:η (e 14575842679936056251)=u*w:=by
  rw[<-jRn,<-a,<-cP5,<-cP5,h0,h1,h2]
  unfold cvx
  ring
 have c:η (e 17900466663577017690)=u^33*w:=by
  rw[<-jbI,<-a,<-cP5,<-cP5,h0,h1,h2]
  unfold cvx
  ring
 apply flags.2.2
 apply η.injective
 rw[map_mul,map_pow,map_mul,map_pow,c,b]
 dsimp only[w]
 ring
end
section
set_option maxHeartbeats 5000000
open ProximityPrize.SubmissionBinaryLower.dAe Fq
variable {l h p:F[X]}
private lemma dGM(p:F[X])(n:ℕ):
    (p^32).coeff (n*32)=(p.coeff n)^32:=by
  rw[show (32:ℕ)=2^5 by decide,<-map_iterateFrobenius_expand 2,coeff_map,
     coeff_expand_mul (by positivity),iterateFrobenius_def]
private lemma iLU(p:F[X])(n:ℕ)(b:0<n)(a:n<32):
    (p^32).coeff n=0:=by
  rw[show (32:ℕ)=2^5 by decide,<-map_iterateFrobenius_expand 2,coeff_map,
     coeff_expand (by positivity),if_neg (by norm_num;omega),map_zero]
private lemma i4O(μ:F)(r:μ≠0)(m:h+p=C μ*(l+p^32))
    (s:l.natDegree=16)(t:p.natDegree<=2048)(n:ℕ)(u:4<=n)(q:n<32):
    (h.coeff (n*32))^32=μ^32*(h.coeff n)^1024+(μ^32)^33*(l.coeff n)^1024+
      μ⁻¹*h.coeff (n*32*32):=by
  have c (k:ℕ):p.coeff k=h.coeff k+μ*(l.coeff k+(p^32).coeff k):=by
    have e:=congrArg (fun v:F[X]=>v.coeff k) m
    rw[coeff_add,coeff_C_mul,coeff_add] at e
    rw[add_comm] at e
    exact(CharTwo.add_eq_iff_eq_add.mp e).trans (add_comm _ _)
  have f:=c n
  rw[iLU p n (by omega) q,add_zero] at f
  have g:=c (n*32)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:l.natDegree<n*32),zero_add,dGM,f] at g
  have j:=c (n*32*32)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:p.natDegree<n*32*32),
    coeff_eq_zero_of_natDegree_lt (by omega:l.natDegree<n*32*32),zero_add,dGM] at j
  rw[CharTwo.add_eq_zero.mp j.symm,<-mul_assoc,inv_mul_cancel₀ r,one_mul,g]
  have d (a b:F):(a+b)^32=a^32+b^32:=by
    rw[show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2]
  simp only[d,mul_pow]
  have o:=CharTwo.two_eq_zero (R:=F)
  linear_combination -(μ^32*(h.coeff n)^1024+(μ^32)^33*(l.coeff n)^1024)*o
private lemma irD(η:BF64 →+* F)(μ:F)(k:μ≠0)
    (h:linear η aFZ+p=C μ*(linear η anF+p^32))
    (g:p.natDegree<=2048):False:=by
  let φ:BF64 →+* F:=(iterateFrobenius F 2 10).comp η
  have f (x:BF64):φ x=(η x)^1024:=by
    dsimp only[φ,RingHom.comp_apply]
    rw[iterateFrobenius_def]
<;>rfl
  have e (j:ℕ)(lo:2<=j)(hi:j<=4)(a b c d:BF64)
      (ha:Gg aFZ j=a)(hb:Gg anF j=b)
      (hc:c^1024=Gg aFZ (j+10))(hd:d^32=Gg aFZ (j+5)):
      φ d=μ^32*φ a+(μ^32)^33*φ b+μ⁻¹*φ c:=by
    have r:=i4O μ k h (A73.unt η).dl g (2^j)
      (Nat.pow_le_pow_right (by decide:0 < (2:ℕ)) lo)
      (Nat.pow_lt_pow_right (by decide:1 < (2:ℕ)) (show j<5 by omega))
    rw[show (2:ℕ)^j*32*32=2^(j+10) by rw[pow_add];ring,
       show (2:ℕ)^j*32=2^(j+5) by rw[pow_add];ring,
       uek,uek,uek,uek,ha,hb,<-hc,<-hd,map_pow,map_pow] at r
    rw[f,f,f,f]
    rw[<-pow_mul] at r
    exact r
  apply iFC φ (u:=μ^32) (v:=μ⁻¹)
  ·exact e 2 (by decide) (by decide) a0 b0 c0 d0 rfl rfl (by decide+kernel) (by decide+kernel)
  ·exact e 3 (by decide) (by decide) a1 b1 c1 d1 rfl rfl (by decide+kernel) (by decide+kernel)
  ·exact e 4 (by decide) (by decide) a2 b2 c2 d2 rfl rfl (by decide+kernel) (by decide+kernel)
end
section
set_option maxHeartbeats 3500000
variable {l y E D H B K e p:F[X]}
private lemma isI(a:F[X])(d:a.natDegree<=1):
  LS a=C (C (a.coeff 1))*Polynomial.X+C a:=by
 have h:=eq_X_add_C_of_natDegree_le_one d
 have c:LS (Polynomial.X:F[X])=Polynomial.X+C Polynomial.X:=by
  rw[LS,Polynomial.map_X,taylor_X]
<;>ring
 have b (u:F):LS (C u)=C (C u):=by rw[LS,Polynomial.map_C,taylor_C]
 conv=>lhs;rw[h,bz4,aZC,b,b,c]
 conv=>rhs;rhs;rw[h,map_add,map_mul]
 ring
private lemma fAo(p E:F[X])(d:E.natDegree<=1):
  (LS (p*E)).coeff 17=(LS p).coeff 16*C (E.coeff 1)+(LS p).coeff 17*E:=by
 rw[aZC,isI E d,mul_add,coeff_add,<-mul_assoc,coeff_mul_X,coeff_mul_C,coeff_mul_C]
private lemma fIh{h:F[X]}(a:agF h)(v:F[X])(i:ℕ)(c:0 < i)(b:i<32):
  (LS (h*v^32)).coeff i=C (h.coeff i)*v^32:=by
 obtain⟨q,hq⟩:=bY2 v
 rw[aZC,hq,mul_add,mul_left_comm _ (Polynomial.X^32),coeff_add,coeff_X_pow_mul',
   if_neg (by omega),add_zero,coeff_mul_C,bz5 a,coeff_add,coeff_map,
   coeff_C,if_neg (by omega),add_zero]
private lemma epn(p B:F[X])(db:B.natDegree=0)(i:ℕ):
  (LS (p*B)).coeff i=(LS p).coeff i*B:=by
 have a:LS B=C B:=by
  rw[eq_C_of_natDegree_eq_zero db,LS,Polynomial.map_C,taylor_C]
 rw[aZC,a,coeff_mul_C]
private lemma ipQ(r:agF l)(t:agF y)(o:agF H)
    (j:l.natDegree=16)(dy:y.natDegree=16)
    (a:D.natDegree=1)(g:E.natDegree=1)(db:B.natDegree=0)
    (k:e.natDegree=32)(I:K.natDegree<=64)
    (v:K=H*E+p*D)(x:p*B=l*(e*D)^32+y*E^32+K^32):False:=by
  have h (i:ℕ)(hi:0 < i)(lt:i<32):
      (LS p).coeff i*B=C (l.coeff i)*(e*D)^32+C (y.coeff i)*E^32:=by
    rw[<-epn p B db,x,bz4,bz4,coeff_add,coeff_add,
       fIh r _ i hi lt,fIh t _ i hi lt,cQi K i hi lt,add_zero]
  have b:=h 17 (by decide) (by decide)
  rw[coeff_eq_zero_of_natDegree_lt (by omega:l.natDegree<17),
     coeff_eq_zero_of_natDegree_lt (by omega:y.natDegree<17),
     map_zero,zero_mul,zero_mul,add_zero] at b
  have d:=h 16 (by decide) (by decide)
  let V:=C (l.coeff 16)*(e*D)^32*C (D.coeff 1)
  have M:V.natDegree=1056:=by
    have m:l.coeff 16≠0:=by
      rw[<-j]
      exact leadingCoeff_ne_zero.mpr (by intro z;rw[z,natDegree_zero] at j;omega)
    have s:D.coeff 1≠0:=by
      rw[<-a]
      exact leadingCoeff_ne_zero.mpr (by intro z;rw[z,natDegree_zero] at a;omega)
    have c:e≠0:=by intro z;rw[z,natDegree_zero] at k;omega
    have f:D≠0:=by intro z;rw[z,natDegree_zero] at a;omega
    dsimp only[V]
    rw[natDegree_mul (mul_ne_zero (C_ne_zero.mpr m) (pow_ne_zero _ (mul_ne_zero c f))) (C_ne_zero.mpr s),
      natDegree_mul (C_ne_zero.mpr m) (pow_ne_zero _ (mul_ne_zero c f)),natDegree_pow,
      natDegree_mul c f,natDegree_C,natDegree_C,k,a]
<;>norm_num
  have J:((LS (H*E)).coeff 17*B).natDegree<=1:=by
    rw[fAo _ _ g.le,bz5 o]
    have w:=natDegree_mul_le (p:=(H.map C+C H).coeff 16) (q:=C (E.coeff 1))
    have A:=natDegree_mul_le (p:=(H.map C+C H).coeff 17) (q:=E)
    have n (i:ℕ)(hi:i≠0):((H.map C+C H).coeff i).natDegree=0:=by
      rw[coeff_add,coeff_C,if_neg hi,add_zero,coeff_map,natDegree_C]
    apply natDegree_mul_le.trans
    rw[db,add_zero]
    exact(natDegree_add_le _ _).trans (max_le (w.trans (by rw[natDegree_C];have:=n 16 (by decide);omega))
       (A.trans (by have:=n 17 (by decide);omega)))
  have N:(C (y.coeff 16)*E^32*C (D.coeff 1)).natDegree<=32:=by
    apply natDegree_mul_le.trans
    rw[natDegree_C,add_zero]
    exact natDegree_mul_le.trans (by rw[natDegree_C,natDegree_pow,g]<;>norm_num)
  have u:((LS K).coeff 17*B).natDegree<=64:=
    natDegree_mul_le.trans (by have:=Small.bWc K 17;omega)
  have G:V=(LS K).coeff 17*B-(LS (H*E)).coeff 17*B-C (y.coeff 16)*E^32*C (D.coeff 1):=by
    dsimp only[V]
    rw[v,bz4,coeff_add,fAo p D a.le]
    linear_combination -C (D.coeff 1)*d-D*b
  have lt:V.natDegree<=64:=by
    rw[G]
    exact(natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le u (by omega))) (by omega))
  omega
end
section
set_option maxHeartbeats 4800000
open Fq
variable {e p A B:F[X]}
private lemma isf(η:BF64 →+* F)(db:B.natDegree=0)(j:B≠0)
    (t:e.natDegree=0)(m:e≠0)(s:A.natDegree=0)(w:p.natDegree=2048)
    (n:(linear η aFZ*e+p)*B=(linear η anF*e^32+p^32)*A):False:=by
  let a:=A.coeff 0
  let b:=B.coeff 0
  let c:=e.coeff 0
  have q:A=C a:=eq_C_of_natDegree_eq_zero s
  have k:B=C b:=eq_C_of_natDegree_eq_zero db
  have d:e=C c:=eq_C_of_natDegree_eq_zero t
  have r:b≠0:=by intro h;rw[k,h,map_zero] at j;contradiction
  have l:c≠0:=by intro h;rw[d,h,map_zero] at m;contradiction
  let f:=p*C (c⁻¹)
  let μ:=c^32*a/(c*b)
  have y:C μ*(e*B)=e^32*A:=by
    rw[d,k,q,<-map_mul,<-map_mul,<-map_pow,<-map_mul]
    exact congrArg C (div_mul_cancel₀ _ (mul_ne_zero l r))
  have x:p=f*e:=by
    dsimp only[f]
    rw[d,mul_assoc,<-map_mul,inv_mul_cancel₀ l,map_one,mul_one]
  have g:linear η aFZ+f=C μ*(linear η anF+f^32):=by
    apply mul_right_cancel₀ (mul_ne_zero m j)
    rw[mul_right_comm (C μ),y]
    rw[x,mul_pow] at n
    linear_combination n
  have u:f.natDegree<=2048:=by
    dsimp only[f]
    exact natDegree_mul_le.trans (by rw[natDegree_C,w])
  by_cases o:μ=0
  ·rw[o,map_zero,zero_mul,CharTwo.add_eq_zero] at g
   have v:(linear η aFZ).natDegree=65536:=Kt η aFZ 16 (by decide) (by decide+kernel)
   rw[g] at v
   omega
  exact irD η μ o g u
private lemma ioR[PerfectRing F 2]{l y H:F[X]}
  (d:agF l)(f:agF y)(c:agF H)
  (r:l.natDegree=16)(dy:y.natDegree=16)
  (o:e.natDegree=32)(j:A.natDegree=32)(db:B.natDegree=0)(g:B≠0)
  (v:e≠0)(G:p.natDegree=2048)(z:a5F A)(C:a5F (e*B))
  (w:H^32*(e*B)+p^32*A=p*B+(l*(e^32*A)+y*(e*B))):False:=by
 obtain⟨D,hd⟩:=dxi A z
 obtain⟨E,he⟩:=dxi (e*B) C
 have m:D.natDegree=1:=by rw[hd,natDegree_pow] at j;omega
 have h:E.natDegree=1:=by
  have n:=congrArg natDegree he
  rw[natDegree_mul v g,natDegree_pow] at n
  omega
 let K:=H*E+p*D
 have b:p*B=l*(e*D)^32+y*E^32+K^32:=by
  have k:K^32=H^32*(e*B)+p^32*A:=by
   dsimp only[K]
   rw[he,hd,show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,mul_pow,mul_pow]
  rw[k,w,mul_pow,<-hd,<-he,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have a:K.natDegree<=64:=by
  have s:(l*(e*D)^32+y*E^32).natDegree<=1072:=by
   have t:=natDegree_mul_le (p:=e) (q:=D)
   refine(natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_))
   ·rw[natDegree_pow];omega
   ·rw[natDegree_pow];omega
  have x:K^32=p*B-(l*(e*D)^32+y*E^32):=by linear_combination -b
  have u:=natDegree_sub_le (p*B) (l*(e*D)^32+y*E^32)
  rw[<-x,natDegree_pow] at u
  have I:=natDegree_mul_le (p:=p) (q:=B)
  omega
 exact ipQ d f c r dy m h db o a rfl b
end
section
set_option maxHeartbeats 5100000
open ProximityPrize.SubmissionBinaryLower.dAe Fq
variable {B S T D N Ydeg78 E K l:F[X]}
private lemma fIc(p:F[X])(i:ℕ):
  ((LS p).coeff i).coeff 0=p.coeff i:=by
 rw[aQ3,hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul]
private lemma ijx(l K V Q:F[X])(n:ℕ)
  (e:V≠0)(a:V.natDegree=0)(q:Q=K*V)
  (t:C (l.coeff 1)*(LS Q).coeff n=C (l.coeff n)*Q.derivative):
  l.coeff 1*K.coeff n=l.coeff n*K.coeff 1:=by
 subst Q
 have b:(K*V).derivative=(LS (K*V)).coeff 1:=by rw[aQ3,hasseDeriv_one]
 rw[b,epn K V a n,epn K V a 1,<-mul_assoc,<-mul_assoc] at t
 have d:C (l.coeff 1)*(LS K).coeff n=C (l.coeff n)*(LS K).coeff 1:=
  mul_right_cancel₀ e t
 have c:=congrArg (fun v:F[X]=>v.coeff 0) d
 rw[coeff_C_mul,coeff_C_mul,fIc,fIc] at c
 exact c
private lemma iFY(c:agF l)(a:S≠0)(b:B≠0)
    (ds:S.natDegree=0)(db:B.natDegree=0)
    (f:∀ i:ℕ,i<32->(ajy (B*K) S 1).coeff i*(line l S).coeff 1=
        (ajy (B*K) S 1).coeff 1*(line l S).coeff i)
    (n:ℕ)(e:0<n)(d:n<32):
    l.coeff 1*K.coeff n=l.coeff n*K.coeff 1:=by
  apply ijx l K (B*S^31) (B*K*S^31) n
  ·exact mul_ne_zero b (pow_ne_zero _ a)
  ·rw[natDegree_mul b (pow_ne_zero _ a),db,natDegree_pow,ds,Nat.mul_zero,Nat.add_zero]
  ·rw[mul_comm B K,mul_assoc]
  ·exact exQ (P:=B*K) c a f n e d
private lemma isa(c:l.natDegree=16)
    (ds:S.natDegree=0)(dt:T.natDegree=0)(db:B.natDegree=0)
    (a:E=N^32*(B*T)+S*(l*T^32+D^32))(b:E.natDegree<=84)
    (i:ℕ)(d:4<=i):
    S.coeff 0*(D.coeff i)^32=(N.coeff i)^32*(B.coeff 0*T.coeff 0):=by
  have h:=congrArg (fun p:F[X]=>p.coeff (i*32)) a
  rw[coeff_eq_zero_of_natDegree_lt (by omega:E.natDegree < i*32),coeff_add,
      eq_C_of_natDegree_eq_zero db,eq_C_of_natDegree_eq_zero dt,eq_C_of_natDegree_eq_zero ds,
      <-map_mul,coeff_mul_C,dGM,coeff_C_mul,coeff_add,<-map_pow (C:F→+*F[X]) (T.coeff 0) 32,coeff_mul_C,
      coeff_eq_zero_of_natDegree_lt (by omega:l.natDegree < i*32),zero_mul,zero_add,dGM] at h
  exact(CharTwo.add_eq_zero.mp h.symm).symm
private lemma izf(η:BF64 →+* F)(ds:S.natDegree=0)(dt:T.natDegree=0)
    (db:B.natDegree=0)(o:S≠0)(H:T≠0)(p:B≠0)
    (A:(linear η anF).coeff 1≠0)
    (g:N.coeff 4=η c0)(j:N.coeff 8=η c1)(k:N.coeff 16=η c2)
    (r:E=N^32*(B*T)+S*(linear η anF*T^32+D^32))(q:E.natDegree<=84)
    (w:K=D+linear η A73.akR*T)
    (G:∀ i:ℕ,i<32->(ajy (B*K) S 1).coeff i*(line (linear η anF) S).coeff 1=
        (ajy (B*K) S 1).coeff 1*(line (linear η anF) S).coeff i):False:=by
  let l:=linear η anF
  let y:=linear η A73.akR
  let φ:BF64 →+* F:=(iterateFrobenius F 2 5).comp η
  have e (z:BF64):φ z=(η z)^32:=by
    dsimp only[φ,RingHom.comp_apply]
    rw[iterateFrobenius_def]
<;>rfl
  let t:=(l.coeff 1)^32*(T.coeff 0)^32*S.coeff 0
  let u:=(K.coeff 1)^32*S.coeff 0
  let v:=(l.coeff 1)^32*(B.coeff 0*T.coeff 0)
  have d (i:ℕ)(lo:4<=i)(hi:i<32)(a b c:BF64)
      (ha:y.coeff i=η a)(hb:l.coeff i=η b)(hc:N.coeff i=η c):
      t*φ a+u*φ b+v*φ c=0:=by
    have f:=iFY (add_linear η anF) o p ds db G i (by omega) hi
    change l.coeff 1*K.coeff i=l.coeff i*K.coeff 1 at f
    have s:K.coeff i=D.coeff i+y.coeff i*T.coeff 0:=by
      rw[w,coeff_add,eq_C_of_natDegree_eq_zero dt,coeff_mul_C,coeff_C_zero]
    rw[s,ha,hb] at f
    have n:=congrArg (fun x:F=>x^32) f
    rw[show (32:ℕ)=2^5 by decide,mul_pow,mul_pow,add_pow_char_pow _ _ 2,mul_pow] at n
    have m:=isa (A73.unt η).dl ds dt db r q i lo
    rw[hc] at m
    dsimp only[t,u,v]
    rw[e,e,e]
    linear_combination (S.coeff 0)*n- (l.coeff 1)^32*m+
      ((K.coeff 1)^32*S.coeff 0*(η b)^32)*
       CharTwo.two_eq_zero (R:=F)
  have C:S.coeff 0≠0:=by intro h;apply o;exact(eq_C_of_natDegree_eq_zero ds).trans (by rw[h,map_zero])
  have I:T.coeff 0≠0:=by intro h;apply H;exact(eq_C_of_natDegree_eq_zero dt).trans (by rw[h,map_zero])
  apply iFB φ (t:=t) (u:=u) (v:=v) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ A) (pow_ne_zero _ I)) C)
  ·exact d 4 (by decide) (by decide) a0 b0 c0
     (uek η A73.akR 2) (uek η anF 2) g
  ·exact d 8 (by decide) (by decide) a1 b1 c1
     (uek η A73.akR 3) (uek η anF 3) j
  ·exact d 16 (by decide) (by decide) a2 b2 c2
     (uek η A73.akR 4) (uek η anF 4) k
end
section
set_option maxHeartbeats 5800000
open Fq
private def dHZ:List BF64:=[iU 1462363865569063631,iU 13441323501902239633,
 iU 2322049297448366215,iU 7356811269969866638,iU 495541006127658561]
private def ce3:List BF64:=[iU 14507540657468855355,iU 9605351795903344506,
 iU 12650599774402462991,iU 6999958194050891920,iU 11585076597524068211,iU 5720810528518376241,1]
private lemma iPc(η:BF64 →+* F):
  linear η A73.aph=linear η dHZ+(linear η ce3)^32:=by
 have a:A73.aph=plus dHZ (Fq.shift 5 ce3):=by decide+kernel
 unfold linear
 rw[a,afO,avk]
 rfl
variable {A V z P T l D R X₀ p e B H y:F[X]}
private lemma iPk(a:agF l)(c:l.coeff 1≠0)(g:A≠0)(f:z≠0)
  (e:(A*P).derivative≠0)(j:V^32=A*z)(k:l*T^32+D^32=P*z):
  T≠0/\32*T.natDegree+A.natDegree=(A*P).derivative.natDegree+z.natDegree:=by
 have zero:(A*z).derivative=0:=by rw[<-j,A73.u0E]
 rw[derivative_mul] at zero
 have h:A*(C (l.coeff 1)*T^32)=(A*P).derivative*z:=by
  rw[<-dxm a k,derivative_mul,derivative_mul]
  linear_combination P*zero-(P*A.derivative*z)*CharTwo.two_eq_zero (R:=F[X])
 have b:T≠0:=by
  intro m
  rw[m,zero_pow (by decide:(32:ℕ)≠0),mul_zero,mul_zero] at h
  exact mul_ne_zero e f h.symm
 refine⟨b,?_⟩
 have d:=congrArg natDegree h
 rw[natDegree_mul e f,natDegree_mul g (mul_ne_zero (C_ne_zero.mpr c) (pow_ne_zero _ b)),
   natDegree_mul (C_ne_zero.mpr c) (pow_ne_zero _ b),natDegree_pow,natDegree_C] at d
 omega
private lemma iP6(a:V^32=A*z)(b:l*T^32+D^32=e*B*z)
    (c:((y+H^32)*e+p)*B=(l*e^32+p^32)*A)
    (d:R=e*V+H*T)(f:X₀=p*V+H*D):
    l*R^32+X₀^32=(p+y*e)*B*z:=by
  calc
    _=(l*e^32+p^32)*V^32+H^32*(l*T^32+D^32):=by
      rw[d,f,show (32:ℕ)=2^5 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
      simp only[mul_pow]
      ring
    _=_:=by
      rw[a,b,<-mul_assoc,<-c]
      linear_combination (H^32*e*B*z)*CharTwo.two_eq_zero (R:=F[X])
private lemma fOj(a:l.natDegree=16):
    32*D.natDegree<=(l*T^32+D^32).natDegree /\
    (T≠0->32*T.natDegree+16<=(l*T^32+D^32).natDegree):=by
  by_cases c:T=0
  ·rw[c,zero_pow (by decide:(32:ℕ)≠0),mul_zero,zero_add,natDegree_pow]
   simp
  have e:l≠0:=by intro d;rw[d,natDegree_zero] at a;omega
  have b:(l*T^32).natDegree=16+32*T.natDegree:=by
    rw[natDegree_mul e (pow_ne_zero _ c),a,natDegree_pow]
  rw[A73.aJ9 (by rw[b,natDegree_pow];omega),b,natDegree_pow]
  omega
private lemma iMk(f:l.natDegree=16)(dy:y.natDegree=16)
  (h:l*T^32+D^32=e*B*z)(j:l*R^32+X₀^32=(p+y*e)*B*z):
  32*D.natDegree<=e.natDegree+B.natDegree+z.natDegree /\
  32*R.natDegree+16<=B.natDegree+z.natDegree+max (e.natDegree+16) p.natDegree /\
  32*X₀.natDegree<=B.natDegree+z.natDegree+max (e.natDegree+16) p.natDegree:=by
 have t:=fOj (D:=D) (T:=T) f
 have x:=fOj (D:=X₀) (T:=R) f
 rw[h] at t
 rw[j] at x
 have a:=natDegree_mul_le (p:=e*B) (q:=z)
 have b:=natDegree_mul_le (p:=e) (q:=B)
 have c:=natDegree_mul_le (p:=(p+y*e)*B) (q:=z)
 have d:=natDegree_mul_le (p:=p+y*e) (q:=B)
 have u:=natDegree_add_le p (y*e)
 have v:=natDegree_mul_le (p:=y) (q:=e)
 by_cases g:R=0
 ·rw[g,natDegree_zero];omega
 have:=x.2 g
 omega
end
section
set_option maxHeartbeats 5700000
open Fq
variable {B S T D N Ydeg78 E K l z R X₀ M J e p H y G U:F[X]}
private lemma jUs(a:agF l)(g:l.coeff 1≠0)
  (f:U=G*B)(d:U=l*e^32+p^32)(b:IsCoprime B e):B.Separable:=by
 have c:IsCoprime B (C (l.coeff 1)):=by
  refine⟨0,C ((l.coeff 1)⁻¹),?_⟩
  rw[zero_mul,zero_add,<-map_mul,inv_mul_cancel₀ g,map_one]
 have h:=dxm (P:=U) (z:=1) (T:=e) (D:=p) a (by rw[mul_one,d])
 rw[mul_one] at h
 have u:IsCoprime B U.derivative:=by rw[h];exact c.mul_right b.pow_right
 rw[f,derivative_mul] at u
 rw[separable_def]
 exact u.of_mul_add_right_right.of_mul_right_right
private lemma iob(f:J=(y+H^32)*e+p)
  (j:R=e*(z*S)+H*T)(r:X₀=p*(z*S)+H*D)
  (g:K=D+y*T)(l:S≠0)(s:z≠0)(n:T≠0)
  (A:60<=(z*S).natDegree)(x:T.natDegree<=105)(u:D.natDegree<=105)
  (w:R.natDegree<=105)(C:X₀.natDegree<=105)
  (v:e.natDegree<=2045)(o:(J*e).derivative≠0)
  (B:e.natDegree+156<=(J*e).derivative.natDegree):(K*T).derivative≠0:=by
 let a:=p*T+e*D
 have b:z*S*a=X₀*T+R*D:=by
  dsimp only[a]
  rw[r,j]
  linear_combination -(H*D*T)*CharTwo.two_eq_zero (R:=F[X])
 have t:a.natDegree<=155:=by
  by_cases h:a=0
  ·rw[h,natDegree_zero];omega
  have c:=natDegree_add_le (X₀*T) (R*D)
  rw[<-b,natDegree_mul (mul_ne_zero s l) h] at c
  have k:=natDegree_mul_le (p:=X₀) (q:=T)
  have m:=natDegree_mul_le (p:=R) (q:=D)
  omega
 apply itn (H:=H) (d:=a) _ n o (by omega)
 dsimp only[a]
 rw[f,g]
 linear_combination -(e*D)*CharTwo.two_eq_zero (R:=F[X])
private lemma imN(dy:y.natDegree=16)(g:M.natDegree=16)
  (a:B.natDegree<=1620)(l:T.natDegree<=105)(f:D.natDegree<=105)
  (k:R.natDegree<=105)(m:X₀.natDegree<=105):
  (B*(R+M*T)).natDegree<=B.natDegree+max R.natDegree (16+T.natDegree) /\
  (B*(X₀+M*D+y*(R+M*T))).natDegree<=1767:=by
 have h:=(natDegree_add_le R (M*T))
 have j:=natDegree_mul_le (p:=M) (q:=T)
 have b:=natDegree_mul_le (p:=M) (q:=D)
 have c:=natDegree_mul_le (p:=y) (q:=R+M*T)
 have d:=natDegree_add_le X₀ (M*D)
 have e:=natDegree_add_le (X₀+M*D) (y*(R+M*T))
 constructor<;>apply natDegree_mul_le.trans<;>omega
private lemma ioC[PerfectRing F 2](η:BF64 →+* F)
  (b:l=linear η anF)(a:y=linear η A73.akR)
  (v:H=linear η A73.aph)
  (d:agF l)(j:l.coeff 1≠0)
  (jx:J=(y+H^32)*e+p)(u:l*T^32+D^32=e*B*z)(ex:l*R^32+X₀^32=(p+y*e)*B*z)
  (k:R=e*(z*S)+H*T)(C:X₀=p*(z*S)+H*D)
  (m:S≠0)(zn:z≠0)(n:T≠0)(o:B≠0)
  (q:IsCoprime B e)(G:IsCoprime B S)(W:IsCoprime B z)(c:B.Separable)
  (vw:60<=(z*S).natDegree)(ds:S.natDegree<=132)
  (V:B.natDegree<=1620)(A:T.natDegree<=105)(s:D.natDegree<=105)
  (O:R.natDegree<=105)(Q:X₀.natDegree<=105)
  (x:B.natDegree=0->R.natDegree<=84)
  (ed:e.natDegree<=2045)(wn:(J*e).derivative≠0)
  (wd:e.natDegree+156<=(J*e).derivative.natDegree):False:=by
 let M:=linear η dHZ
 let N:=linear η ce3
 let K:=D+y*T
 let E:=B*(R+M*T)
 have i:M.natDegree=16:=Kt η dHZ 4 (by decide) (by decide+kernel)
 have f:N.natDegree=64:=Kt η ce3 6 (by decide) (by decide+kernel)
 have dl:l.natDegree=16:=b.symm ▸ (A73.unt η).dl
 have dy:y.natDegree=16:=a.symm ▸ (A73.unt η).dy
 have U:agF y:=by rw[a];exact add_linear _ _
 have t:y.coeff 8*l.coeff 16≠y.coeff 16*l.coeff 8:=by
  rw[a,b,show (8:ℕ)=2^3 by decide,show (16:ℕ)=2^4 by decide,uek,uek,uek,uek]
  exact iyR η
 have kw:=iob jx k C (show K=D+y*T from rfl) m zn n vw A s O Q ed wn wd
 have h:H=M+N^32:=v.trans (iPc η)
 have g:E=N^32*(B*T)+S*(l*T^32+D^32):=by
  dsimp only[E]
  rw[u,k,h]
  linear_combination (B*M*T)*CharTwo.two_eq_zero (R:=F[X])
 obtain⟨e0,e1⟩:=imN dy i V A s O Q
 have I:E.natDegree<=B.natDegree+max R.natDegree (16+T.natDegree):=e0
 have w:E.natDegree<=1767:=by omega
 rw[h] at k C
 obtain⟨tc,tq⟩:=iAi (P:=B*K) (E:=B*(X₀+M*D+y*(R+M*T))) d u ex k C rfl rfl (by rw[f];omega) (by rw[f];omega)
 have zero:=isc c G d U j dl dy f t m n o rfl kw (by omega) g w tc tq
 have r:=ioH q G W c zero (dxm d u)
 have wa:=x r
 obtain⟨ds0,dt0,_⟩:=ihH d j dl dy f m n o (show K=D+y*T from rfl)
   ds r (by omega) g (by omega) tq zero
 rw[b] at j g tq
 exact izf (N:=N) η ds0 dt0 r m n o j (uek η ce3 2) (uek η ce3 3)
  (uek η ce3 4) g (by omega) (by dsimp only[K];rw[a]) tq
end
section
open Fq
set_option maxHeartbeats 7200000
private lemma i8y[PerfectRing F 2](η:BF64 →+* F){S:Source F}{h l p G A B:F[X]}(f:Frame S 32 65536 h l p)
    (wa:h=linear η aFZ)(I:l=linear η anF)
 (k:l.coeff 1≠0)(jj:S.J=G*A)(n:S.U=G*B)
 (W:IsCoprime A B)(m:G≠0)(g:A≠0)(bn:B≠0)(wn:(S.J*S.e).derivative≠0)
 (v:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
 (lo:65351<=S.U.natDegree+S.e.natDegree)(x:S.U.natDegree+S.e.natDegree<=67499)
 (low:S.U.natDegree+S.e.natDegree<=67209∨S.e.natDegree+156<=(S.J*S.e).derivative.natDegree)
    (ch:30*A.natDegree+31*B.natDegree<=31*(S.J*S.e).derivative.natDegree)
 (wd:(S.J*S.e).derivative.natDegree<=S.e.natDegree+max S.e.natDegree p.natDegree):
 ∀ i:ℕ,i<32->(ajy S.J S.e B).coeff i=S.e^33*(line l A).coeff i:=by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[n,natDegree_mul m bn]
 have jd:=f.jd
 rw[jj,natDegree_mul m g] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have V:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have cr:=dC2 _ _ _ _ _ _ _ _ _ jj n V f.low f.ej f.high m g W wn k v
 have Q:=dNQ jj n V f.low m
 have N:=bOZ f.low
 have tc (i:ℕ)(x:i<32):
   (ajy A (S.e*B) 1).coeff i*(line l A).coeff 1 =
   (ajy A (S.e*B) 1).coeff 1*(line l A).coeff i:=by
  apply mul_left_cancel₀ m
  rw[<-mul_assoc,<-mul_assoc,<-Q i x,<-Q 1 (by decide),sub_mul,sub_mul,cr i x]
  ring
 have tz:(A*(S.e*B)).derivative=0:=by
  by_contra O
  have c:=charge l A (A*(S.e*B)) g O (dvd_mul_right _ _) N k (by
   intro i M
   have t:=tc i (by omega)
   rw[bmE _ _ N,a2f,mul_one] at t
   rw[<-t,mul_comm _ (C _*A)]
   exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have d:=Q 1 (by decide)
  rw[a2f,a2f,mul_one,bmE _ _ N] at d
  have sd:=natDegree_sub_le ((S.J*S.e).derivative*B) (S.e^33*(C (l.coeff 1)*A))
  rw[d,natDegree_mul m O] at sd
  have le:=natDegree_mul_le (p:=(S.J*S.e).derivative) (q:=B)
  have cn:C (l.coeff 1)≠0:=C_ne_zero.mpr k
  have dn:(S.e^33*(C (l.coeff 1)*A)).natDegree=33*S.e.natDegree+A.natDegree:=by
   rw[natDegree_mul (pow_ne_zero _ f.en) (mul_ne_zero cn g),natDegree_pow,
      natDegree_mul cn g,natDegree_C,zero_add]
  have hd:(A*(S.e*B)).derivative.natDegree+G.natDegree=33*S.e.natDegree+A.natDegree:=by
   have sl:((S.J*S.e).derivative*B).natDegree<(S.e^33*(C (l.coeff 1)*A)).natDegree:=by omega
   have he:=natDegree_sub_eq_right_of_natDegree_lt sl
   rw[d,natDegree_mul m O,dn] at he
   omega
  have j:A.natDegree+G.natDegree=65536+S.e.natDegree:=by omega
  have u:B.natDegree+G.natDegree=S.U.natDegree:=by omega
  have w:32*(S.J*S.e).derivative.natDegree<=32*S.e.natDegree+S.U.natDegree:=by omega
  obtain⟨_,ed,_,_,_,_,bd,wl⟩:=cUa.range j u lo x top w ch c hd low
  have ac:IsCoprime A (S.e*B):=
    (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right W
  have r:IsCoprime B S.e:=
    (f.redU.of_isCoprime_of_dvd_left (show B∣S.U by rw[n];exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
      (by rw[f.len];exact dvd_pow_self _ (by decide))
  have wb:ajy (S.e*B) A 1= -(ajy A (S.e*B) 1):=by unfold ajy;ring
  obtain⟨a,b,raw⟩:=fIt (P:=S.e*B) f.low k g (by
    intro i M
    rw[wb,coeff_neg,coeff_neg]
    linear_combination -(tc i M))
  obtain⟨z,s,T,D,zn,sn,dd,vv,et,_⟩:=iOE f.low k g ac a b raw
  obtain⟨tn,tt⟩:=iPk f.low k g zn O vv et
  have va:=congrArg natDegree vv
  rw[natDegree_pow,natDegree_mul g zn] at va
  have vs:s.natDegree+z.natDegree=(z*s).natDegree:=by rw[natDegree_mul zn sn,Nat.add_comm]
  have zz:31*z.natDegree<=A.natDegree:=by omega
  let H:=linear η A73.aph
  let y:=linear η A73.akR
  let o:=p*(z*s)+H*D
  let R:=S.e*(z*s)+H*T
  have jx:S.J=(y+H^32)*S.e+p:=by rw[f.ej,wa,A73.bdT]
  have jb:((y+H^32)*S.e+p)*B=(l*S.e^32+p^32)*A:=by rw[<-jx,<-V,jj,n];ring
  have ex:=iP6 vv et jb (show R=_ from rfl) (show o=_ from rfl)
  obtain⟨ff,rr,xx⟩:=iMk (by rw[I];exact(A73.unt η).dl) (A73.unt η).dy et ex
  obtain⟨zcut,vw,_,ds,de,te,re,xe⟩:=cUa.roots j u lo x top w ch c hd low zz va vs tt ff rr xx
  have bs:=W.symm.of_isCoprime_of_dvd_right dd
  exact ioC η I rfl rfl f.low k jx et ex rfl rfl sn zn tn bn r
    bs.of_mul_right_right bs.of_mul_right_left (jUs f.low k n V r)
    vw ds bd te de re xe (by intro db;omega) ed wn wl
 intro i M
 have t:=tc i M
 rw[a2f,tz,zero_mul,zero_mul,bmE _ _ N] at t
 have eq:=(mul_eq_zero.mp t).resolve_right (mul_ne_zero (C_ne_zero.mpr k) g)
 have d:=Q i M
 rw[eq,mul_zero] at d
 exact sub_eq_zero.mp d
private lemma ioV[PerfectRing F 2](η:BF64 →+* F){S:Source F}{h l p G A B:F[X]}(f:Frame S 32 65536 h l p)
    (d:h=linear η aFZ)(s:l=linear η anF)
    (l1:l.coeff 1≠0)(M:l.natDegree=16)
    (jj:S.J=G*A)(m:S.U=G*B)(x:IsCoprime A B)(v:G≠0)(k:A≠0)(b:B≠0)
    (wn:(S.J*S.e).derivative≠0)
    (n:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree)
    (N:65351<=S.U.natDegree+S.e.natDegree)(a:S.U.natDegree+S.e.natDegree<=67499)
    (low:S.U.natDegree+S.e.natDegree<=67209∨S.e.natDegree+156<=(S.J*S.e).derivative.natDegree)
    (ch:30*A.natDegree+31*B.natDegree<=31*(S.J*S.e).derivative.natDegree)
    (wd:(S.J*S.e).derivative.natDegree<=S.e.natDegree+max S.e.natDegree p.natDegree):False:=by
 have ud:S.U.natDegree=G.natDegree+B.natDegree:=by rw[m,natDegree_mul v b]
 have jd:=f.jd
 rw[jj,natDegree_mul v k] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have T:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have ex:=i8y η f d s l1 jj m x v k b wn n N a low ch wd
 have c:=ex 1 (by decide)
 rw[a2f,bmE _ _ (bOZ f.low)] at c
 have I:IsCoprime B S.e:=
  (f.redU.of_isCoprime_of_dvd_left (show B∣S.U by rw[m];exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
    (by rw[f.len];exact dvd_pow_self _ (by decide))
 have dv:B∣C (l.coeff 1):=by
  apply x.symm.dvd_of_dvd_mul_right
  apply(show IsCoprime B (S.e^33) from I.pow_right).dvd_of_dvd_mul_left
  rw[<-c]
  exact dvd_mul_left _ _
 have D:C (l.coeff 1)≠0:=C_ne_zero.mpr l1
 have o:B.natDegree=0:=by
  have g:=natDegree_le_of_dvd dv D
  rw[natDegree_C] at g
  omega
 have V:IsCoprime A (S.e*B):=
   (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right x
 have u (i:ℕ)(a:i<32):=fQ3 jj m T f.low v i a (ex i a)
 have O:=dvh V (fun i _ a=>u i a)
 have Q:=dvh V.symm (fun i _ a=>(u i a).symm)
 have ma:=O.bR0
 have mt:=Q.bR0
 rw[natDegree_mul f.en b] at mt
 have P:=congrArg natDegree c
 rw[natDegree_mul wn b,natDegree_mul (pow_ne_zero _ f.en) (mul_ne_zero D k),natDegree_pow,natDegree_mul D k,natDegree_C,o] at P
 have j:A.natDegree+S.U.natDegree=65536+S.e.natDegree:=by omega
 have w:32*(S.J*S.e).derivative.natDegree<=32*S.e.natDegree+S.U.natDegree:=by omega
 have q:(S.J*S.e).derivative.natDegree=33*S.e.natDegree+A.natDegree:=by omega
 have ta:S.e.natDegree%32=0:=by omega
 obtain⟨ey,lt,ne⟩:=cUa.iI9 j N a top w q ta ma
 by_cases z:A.natDegree+S.e.natDegree=0
 ·have jb:(h*S.e+p)*B=(l*S.e^32+p^32)*A:=by rw[<-f.ej,<-T,jj,m];ring
  rw[d,s] at jb
  exact isf η o b (by omega) f.en (by omega) (by omega) jb
 let H:=linear η A73.aph
 let y:=linear η A73.akR
 have hh:h=y+H^32:=d.trans (A73.bdT η)
 have dy:y.natDegree=16:=(A73.unt η).dy
 have r:=((cQi H).mul Q).add ((cQi p).mul O)
 have md:=r.bR0
 have je:(y+H^32)*S.e*B+p*B=l*S.e^32*A+p^32*A:=by
  have t:S.J*B=S.U*A:=by rw[jj,m];ring
  rw[f.ej,hh,T,add_mul,add_mul _ _ A] at t
  exact t
 have W:H^32*(S.e*B)+p^32*A=p*B+(l*(S.e^32*A)+y*(S.e*B)):=by
  linear_combination je+(p^32*A-p*B-y*(S.e*B))*CharTwo.two_eq_zero (R:=F[X])
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at top;omega
 have ln:l≠0:=by intro z;rw[z,natDegree_zero] at M;omega
 have yn:y≠0:=by intro z;rw[z,natDegree_zero] at dy;omega
 have lp:(l*(S.e^32*A)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[natDegree_mul ln (mul_ne_zero (pow_ne_zero _ f.en) k),natDegree_mul (pow_ne_zero _ f.en) k,
   natDegree_pow,M];omega
 have yp:(y*(S.e*B)).natDegree=16+S.e.natDegree:=by
  rw[natDegree_mul yn (mul_ne_zero f.en b),natDegree_mul f.en b,o,dy];omega
 have d0:(l*(S.e^32*A)+y*(S.e*B)).natDegree=16+32*S.e.natDegree+A.natDegree:=by
  rw[A73.aJ9 (by omega),lp,yp];omega
 have d1:(p*B).natDegree=p.natDegree:=by rw[natDegree_mul pn b,o,add_zero]
 have d2:(H^32*(S.e*B)+p^32*A).natDegree=max p.natDegree (16+32*S.e.natDegree+A.natDegree):=by
  rw[W,A73.aJ9 (by omega),d1,d0]
 rw[d2] at md
 obtain⟨dp,ea,tt⟩:=cUa.i1I j N a top w q ta ma md
 exact ioR f.low (add_linear η A73.akR) (add_linear η A73.aph) M dy
   (by omega) (by omega) o b f.en dp O Q W
private lemma jlK[PerfectRing F 2](η:BF64 →+* F){S:Source F}{h l p:F[X]}(f:Frame S 32 65536 h l p)
    (d:h=linear η aFZ)(j:l=linear η anF)
    (k:(S.J*S.e).derivative≠0)(g:l.coeff 1≠0)
    (q:l.natDegree=16)(v:∃y H:F[X],h=y+H^32/\y.natDegree=16/\H.derivative.natDegree=0)
    (t:S.U.natDegree+S.e.natDegree<=67499)
    (low:S.U.natDegree+S.e.natDegree<=67209∨S.e.natDegree+156<=(S.J*S.e).derivative.natDegree):Pb S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 by_cases b:S.U.natDegree+S.e.natDegree<=65350
 ·exact luS f k g q v b
 obtain⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=ds9 S.J S.U f.jn
 have c:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have o:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have I:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn o]
 have jd:=f.jd
 rw[jj,natDegree_mul gn c] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 refine⟨1,by decide,G,gn,?_,?_⟩
 ·by_contra D
  have C:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
  have a:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
  have be:IsCoprime B S.e:=
   (f.redU.of_isCoprime_of_dvd_left (show B∣S.U by rw[gg];exact dvd_mul_left _ _)).of_isCoprime_of_dvd_right
     (by rw[f.len];exact dvd_pow_self _ (by decide))
  have s:=commonPlus81 S.J S.e S.U h l p G A B jj gg C f.low f.ej f.high gn c ab k g a o (jUs f.low g gg C be)
  have r:=fw6 S.J S.e 1 h p f.ej f.high 1
  rw[a2f,mul_one,natDegree_one,add_zero] at r
  exact ioV η f d j g q jj gg ab gn c o k a (by omega) t low s r
 intro R _ _ σ x y nil u w _
 rw[pow_one] at nil
 rw[nil,add_zero,bez,map_add,map_mul,map_mul]
 change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
 rw[u,w,zero_mul,zero_mul,add_zero]
end
private lemma iWp{K:Type} [Field K](ι:F →+* K)(x:K)
 {A U l:F[X]}(g:A≠0)(j:IsCoprime A U)
 (n:l.coeff 0=0)(o:l.coeff 1≠0)
 (C:∀i:ℕ,i<32->(ajy A U 1).coeff i*(line l A).coeff 1=
    (ajy A U 1).coeff 1*(line l A).coeff i):
 (A.map ι).rootMultiplicity x=0\/31<=(A.map ι).rootMultiplicity x:=by
 let d:=(A.map ι).rootMultiplicity x
 by_cases w:d=0
 ·exact Or.inl w
 right
 change 31<=d
 by_contra! J
 have u:(A.map ι).eval x=0:=(rootMultiplicity_pos (Polynomial.map_ne_zero g)).mp (Nat.pos_of_ne_zero w)
 have I:(U.map ι).eval x≠0:=by
  intro z
  obtain⟨r,s,h⟩:=j.map (Polynomial.mapRingHom ι)
  have m:=congrArg (eval x) h
  change (r*A.map ι+s*U.map ι).eval x=(1:K[X]).eval x at m
  simp only[eval_add,eval_mul,u,z,mul_zero,add_zero,eval_one] at m
  exact zero_ne_one m
 have v:(l.map ι).coeff 1≠0:=by rw[coeff_map];exact(map_ne_zero_iff ι ι.injective).mpr o
 have B:l.map ι≠0:=by intro z;rw[z,coeff_zero] at v;contradiction
 have H:(l.map ι).natTrailingDegree=1:=by
  have p:=natTrailingDegree_le_of_ne_zero v
  have q:=natTrailingDegree_ne_zero.mpr ⟨B,by rw[coeff_map,n,map_zero]⟩
  omega
 have G:taylor x (A.map ι)≠0:=fun e=>Polynomial.map_ne_zero (f:=ι) g ((taylor_eq_zero _ _).mp e)
 have D:(taylor x (A.map ι)).natTrailingDegree=d:=by
  rw[taylor_apply];exact(rootMultiplicity_eq_natTrailingDegree).symm
 have a:(((line l A).coeff d).map ι).eval x=0:=by
  rw[fQH]
  apply coeff_eq_zero_of_lt_natTrailingDegree
  rw[natTrailingDegree_mul B G,H,D];omega
 have c:(((LS A).coeff d).map ι).eval x≠0:=by
  rw[aQ3,<-hasseDeriv_map,<-taylor_coeff,<-D]
  exact coeff_natTrailingDegree_ne_zero.mpr G
 have b:(((ajy A U 1).coeff d).map ι).eval x≠0:=by
  have t:LS (1:F[X])=1:=by simp[LS]
  rw[ajy,t,mul_one,coeff_sub,coeff_C_mul,coeff_C_mul,Polynomial.map_sub,
    Polynomial.map_mul,Polynomial.map_mul,eval_sub,eval_mul,eval_mul,u,zero_mul,sub_zero]
  exact mul_ne_zero I c
 have k:(ajy A U 1).coeff d*(line l A).coeff (1+d)=
       (ajy A U 1).coeff (1+d)*(line l A).coeff d:=by
  apply mul_right_cancel₀ (show (line l A).coeff 1≠0 by rw[bmE _ _ n];exact mul_ne_zero (C_ne_zero.mpr o) g)
  rw[mul_right_comm,C _ (by omega),mul_right_comm ((ajy A U 1).coeff (1+d)) ((line l A).coeff d),C (1+d) (by omega)]
  ring
 have y:=congrArg (fun p:F[X]=>(p.map ι).eval x) k
 simp only[Polynomial.map_mul,eval_mul,a,mul_zero] at y
 exact mul_ne_zero b (cvJ ι x l A g n o) y
private lemma iGo{K:Type} [Field K] [CharP K 2](ι:F →+* K)(x:K)
 {A B J E l:F[X]}(c:B≠0)(j:(A.map ι).eval x≠0)
 (t:l.coeff 0=0)(u:l.coeff 1≠0)
 (f:(ajy J E B).coeff 2*(line l A).coeff 1=(ajy J E B).coeff 1*(line l A).coeff 2)
 (H:(B.map ι).rootMultiplicity x=1)
 (G:((J*E).derivative.map ι)≠0):
 2<=((J*E).derivative.map ι).rootMultiplicity x:=by
 have b:(B.map ι).eval x=0:=(rootMultiplicity_pos (Polynomial.map_ne_zero c)).mp (by omega)
 have k:(B.map ι).derivative.eval x≠0:=by
  intro z
  have m:=(one_lt_rootMultiplicity_iff_isRoot (Polynomial.map_ne_zero c)).mpr ⟨b,z⟩
  omega
 let v:=C E*LS J-C J*LS E
 have y:v.coeff 0=0:=by rw[show v=C E*LS J-C J*LS E from rfl,coeff_sub,coeff_C_mul,coeff_C_mul,bcc,bcc,mul_comm,sub_self]
 have D:v.coeff 1=(J*E).derivative:=by
  have a:LS (1:F[X])=1:=by simp[LS]
  have q:=a2f J E 1
  rw[ajy,a,mul_one,mul_one] at q
  exact q
 have r:(ajy J E B).coeff 2=v.coeff 2*B+(J*E).derivative*B.derivative:=by
  have h:Finset.antidiagonal 2={(0,2),(1,1),(2,0)}:=by decide
  change (v*LS B).coeff 2=_
  rw[coeff_mul,h]
  simp only[Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
   Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton,y,zero_mul,zero_add,
   bcc,aQ3 _ 1,hasseDeriv_one,D]
  ring
 rw[r,a2f,bmE _ _ t] at f
 have d:=congrArg (fun p:F[X]=>(p.map ι).eval x) f
 simp only[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_add,eval_C,
  b,mul_zero,zero_add,zero_mul,<-derivative_map] at d
 have o:ι (l.coeff 1)≠0:=(map_ne_zero_iff ι ι.injective).mpr u
 have g:=(mul_eq_zero.mp ((mul_eq_zero.mp d).resolve_right (mul_ne_zero o j))).resolve_right k
 apply(one_lt_rootMultiplicity_iff_isRoot G).mpr
 rw[<-Polynomial.map_mul,derivative_map] at g
 refine⟨g,?_⟩
 rw[<-derivative_map]
 have s:((J*E).map ι).derivative.derivative=0:=by
  ext n
  rw[coeff_derivative,coeff_derivative,coeff_zero]
  rcases Nat.mod_two_eq_zero_or_one n with e | w
  ·have h:((n+1+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]
  ·have h:((n+1:ℕ):K)=0:=(CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
   simp only[Nat.cast_add,Nat.cast_one] at h
   simp[h]
 rw[s];exact eval_zero
private lemma iMW{K:Type} [Field K] [CharP K 2](ι:F →+* K)
 {S:Source F}{h l p:F[X]}(f:Frame S 32 65536 h l p)
 (r:(S.J*S.e).derivative≠0)(g:l.coeff 1≠0):
 (∀x:K,(S.U.map ι).rootMultiplicity x<=1 ->
   ((S.J.map ι).rootMultiplicity x<=1\/31<=(S.J.map ι).rootMultiplicity x) /\
   ((S.J.map ι).rootMultiplicity x=0->(S.U.map ι).rootMultiplicity x=1 ->
     2<=((S.J*S.e).derivative.map ι).rootMultiplicity x)) \/
 Pb S ((2097152+33*S.U.natDegree+96*S.e.natDegree)/96):=by
 obtain⟨G,A,B,m,n,gn,jj,gg,ab,bez⟩:=ds9 S.J S.U f.jn
 have a:A≠0:=by intro z;exact f.jn (by rw[jj,z,mul_zero])
 have c:B≠0:=by intro z;exact f.un (by rw[gg,z,mul_zero])
 have O:S.U.natDegree=G.natDegree+B.natDegree:=by rw[gg,natDegree_mul gn c]
 have jd:=f.jd
 rw[jj,natDegree_mul gn a] at jd
 have top:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 by_cases M:G.natDegree<=(2097152+33*S.U.natDegree+96*S.e.natDegree)/96
 ·right
  refine⟨1,by decide,G,gn,by omega,?_⟩
  intro R _ _ σ x y nil u v _
  rw[pow_one] at nil
  rw[nil,add_zero,bez,map_add,map_mul,map_mul]
  change S.J.eval₂ σ x*_+S.U.eval₂ σ x*_=0
  rw[u,v,zero_mul,zero_mul,add_zero]
 left
 have b:S.e.natDegree+max S.e.natDegree p.natDegree+B.natDegree+A.natDegree<G.natDegree:=by omega
 have q:S.U=l*S.e^32+p^32:=by rw[f.eu,f.len]
 have j:=dC2 _ _ _ _ _ _ _ _ _ jj gg q f.low f.ej f.high gn a ab r g b
 have o:=dNQ jj gg q f.low gn
 have k:=bOZ f.low
 have D (i:ℕ)(d:i<32):
   (ajy A (S.e*B) 1).coeff i*(line l A).coeff 1 =
   (ajy A (S.e*B) 1).coeff 1*(line l A).coeff i:=by
  apply mul_left_cancel₀ gn
  rw[<-mul_assoc,<-mul_assoc,<-o i d,<-o 1 (by decide),sub_mul,sub_mul,j i d]
  ring
 have s:IsCoprime A (S.e*B):=
   (f.red.of_isCoprime_of_dvd_left (show A∣S.J by rw[jj];exact dvd_mul_left _ _)).mul_right ab
 intro x d
 have H:=iWp ι x a s k g D
 have C:=congrArg (fun p:F[X]=>(p.map ι).rootMultiplicity x) gg
 have w:=congrArg (fun p:F[X]=>(p.map ι).rootMultiplicity x) jj
 simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (Polynomial.map_ne_zero (f:=ι) gn)
   (Polynomial.map_ne_zero c))] at C
 simp only[Polynomial.map_mul,rootMultiplicity_mul (mul_ne_zero (Polynomial.map_ne_zero (f:=ι) gn)
   (Polynomial.map_ne_zero a))] at w
 refine⟨by omega,?_⟩
 intro I N
 have t:(A.map ι).eval x≠0:=by
  intro z
  have:=(rootMultiplicity_pos (Polynomial.map_ne_zero a)).mpr (show (A.map ι).IsRoot x from z)
  omega
 exact iGo ι x c t k g (j 2 (by decide)) (by omega) (Polynomial.map_ne_zero r)
end fw2
end
end ProximityPrize.SubmissionBinaryLower.DE
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
private lemma lKR(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (j:ℕ)(J e:K[X])(F:J≠0)(N:e≠0)
  (t:A.tA B=J^(2^j))(o:B.den=e^(2^j))
  (num:2^j*J.natDegree=524288+B.den.natDegree)
  (f:Finset L)
  (k h:List BF64)(n:ℕ)(P:2^j*n=524288)
  (ld:(linear emb k).natDegree=2^(j+1))
  (split:jF=linear emb k+(linear emb h)^(2^(j+2))):
  let U:=Kr (C A.eta) B.num B.den
  ∃ (S:Source K)(a:K[X]),
   Frame S (2^(j+2)) n (linear emb h) (linear emb k) a /\
   S.J=J/\S.e=e/\S.U=C (A.gamma^4)*U /\
   S.U.natDegree=U.natDegree/\B.den.natDegree=2^j*S.e.natDegree /\
   ∀ M:ℕ,Witness S M->Sw (A.tA B) U f<=(M:ℤ):=by
 intro U
 let a:=J+linear emb h*e
 let g:=A.gamma^4
 let V:=C g*U
 let S:Source K:=⟨e,J,V,2^(j+2)⟩
 have D:U.Separable:=uic (c:=C A.eta) B.coprime
 have x:g≠0:=pow_ne_zero _ A.gamma_ne
 have un:V≠0:=mul_ne_zero (C_ne_zero.mpr x) D.ne_zero
 have z:V.natDegree=U.natDegree:=natDegree_C_mul x
 have w:B.den.natDegree=2^j*e.natDegree:=by rw[o,natDegree_pow]
 have i:J.natDegree=e.natDegree+n:=by
  apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^j by positivity)
  rw[num,Nat.mul_add,P,w,Nat.add_comm]
 have l:IsCoprime J e:=by
  have y:=A.u8l B
  rw[t,o] at y
  exact(IsCoprime.pow_iff (by positivity) (by positivity)).mp y
 have d:V=jF*e^(2^(j+2))+J^(2^(j+2)):=by
  have d:jF*B.den^4=(C A.gamma)^4*U+(A.tA B)^4:=B.amW
  rw[t,o,<- pow_mul,<- pow_mul,show (2:ℕ)^j*4=2^(j+2) by rw[pow_add];rfl] at d
  unfold V g
  rw[map_pow]
  linear_combination -d-J^(2^(j+2))*CharTwo.two_eq_zero (R:=K[X])
 have m:IsCoprime V (e^(2^(j+2))):=by
  have r:IsCoprime (J^(2^(j+2))) (e^(2^(j+2))):=l.pow
  obtain⟨u,v,eq⟩:=r
  refine⟨u,v-u*jF,?_⟩
  rw[d]
  linear_combination eq
 have I:J=linear emb h*e+a:=by
  unfold a
  linear_combination -(linear emb h*e)*CharTwo.two_eq_zero (R:=K[X])
 have O:V=linear emb k*e^(2^(j+2))+a^(2^(j+2)):=by
  unfold a
  rw[d,split,add_pow_char_pow _ _ 2,mul_pow]
  ring
 have G:V.natDegree=max (2^(j+2)*e.natDegree+2^(j+2)/2) (2^(j+2)*a.natDegree):=by
  have H:=A.u0d B j J e t o (linear emb k) (linear emb h) ld split
  rw[z]
  change (Kr (C A.eta) B.num B.den).natDegree=_
  rw[H,w,show (2:ℕ)^(j+2)=2^j*4 by rw[pow_add];rfl,
   show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
   Nat.add_comm]
 have b:Frame S (2^(j+2)) n (linear emb h) (linear emb k) a:=
  ⟨rfl,⟨j+2,rfl⟩,F,N,un,l,m,add_linear _ _,add_linear _ _,I,O,i,G⟩
 refine⟨S,a,b,rfl,rfl,rfl,z,w,?_⟩
 intro M W
 rw[t]
 exact b.bound j U D g rfl W f
lemma uCRW82(ok:A73.Balanced81)(c:A73.uz1 ((algebraMap K L).comp emb))(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(r:J≠0)(l:e≠0)
  (n:A.tA B=J^(2^3))(k:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (df:(J*e).derivative≠0)(b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  let m:=Sw (A.tA B) U b
  m<=(U.natDegree:ℤ) /\
  (U.natDegree<=25856\/39904<=U.natDegree\/(38464<=U.natDegree/\U.natDegree<=4*B.den.natDegree+1728)\/5*m<=71771+2*(U.natDegree:ℤ)):=by
 intro U m
 obtain⟨S,a,f,sj,se,_,dy,dz,bound⟩:=lKR A B 3 J e r l n k num b anF aFZ 65536
  (by decide) (Kt emb anF 4 (by decide) (by decide+kernel)) eC8
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 have w:=bound _ (f.witness (f.direct S.U.natDegree le_rfl))
 refine⟨by rw[<-dy];exact w,?_⟩
 by_cases u:U.natDegree<=25856
 ·exact .inl u
 by_cases o:39904<=U.natDegree
 ·exact .inr (.inl o)
 by_cases EV:1202<S.e.natDegree
 ·exact .inr (.inr (.inl ⟨by omega,by omega⟩))
 let h:=(71771+2*S.U.natDegree)/5
 have dx:(S.J*S.e).derivative≠0:=by rwa[sj,se]
 have d:=Frame.lPa c f (by omega) (by omega) (by omega) (.inr ⟨ok,dx⟩)
   6235 2 1247 5 h (by decide) rfl (by decide) (by omega)
   (by unfold h;omega) (by decide) (by decide) (by unfold h;omega) (by decide)
 have v:=bound _ d
 right;right;right
 unfold m
 unfold h at v
 omega
lemma lZl(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(r:J≠0)(m:e≠0)
  (n:A.tA B=J^(2^3))(l:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (u:(J*e).derivative≠0)(b:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  ((8*67500<=8*U.natDegree+B.den.natDegree ∨ (8*67210<=8*U.natDegree+B.den.natDegree ∧ 8*(J*e).derivative.natDegree<=B.den.natDegree+1240)) /\
   ∀x:L,((J.map (algebraMap K L)).rootMultiplicity x<=1\/31<=(J.map (algebraMap K L)).rootMultiplicity x) /\
    ((J.map (algebraMap K L)).rootMultiplicity x=0->(U.map (algebraMap K L)).rootMultiplicity x=1 ->
     2<=((J*e).derivative.map (algebraMap K L)).rootMultiplicity x)) \/
  96*Sw (A.tA B) U b<=2097152+33*(U.natDegree:ℤ)+12*(B.den.natDegree:ℤ):=by
 intro U
 obtain⟨S,a,f,sj,se,su,dy,dz,bound⟩:=lKR A B 3 J e r m n l num b anF aFZ 65536
  (by decide) (Kt emb anF 4 (by decide) (by decide+kernel)) eC8
 change S.U.natDegree=U.natDegree at dy
 change B.den.natDegree=8*S.e.natDegree at dz
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U b<=(M:ℤ) at bound
 have j:(linear emb anF).coeff 1≠0:=by
  rw[show 1=(2:ℕ)^0 by decide,uek]
  exact(map_ne_zero_iff emb (emb).injective).mpr (by decide+kernel)
 have h:(S.J*S.e).derivative≠0:=by rwa[sj,se]
 by_cases d:(8*67500<=8*U.natDegree+B.den.natDegree ∨ (8*67210<=8*U.natDegree+B.den.natDegree ∧ 8*(J*e).derivative.natDegree<=B.den.natDegree+1240))
 ·rcases fw2.iMW (algebraMap K L) f h j with g|jS
  ·left
   refine⟨d,fun x=>?_⟩
   specialize g x
   have o:C ((algebraMap K L) (A.gamma^4))≠0:=C_ne_zero.mpr
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr (pow_ne_zero _ A.gamma_ne))
   have k:U.Separable:=uic (c:=C A.eta) B.coprime
   rw[sj,se,su,Polynomial.map_mul,Polynomial.map_C,rootMultiplicity_mul (mul_ne_zero o
     (Polynomial.map_ne_zero k.ne_zero)),rootMultiplicity_C,zero_add] at g
   exact g (rootMultiplicity_le_one_of_separable (k.map (f:=algebraMap K L)) x)
  right
  have t:=bound _ (f.witness jS)
  omega
 right
 have dw:(S.J*S.e).derivative.natDegree=(J*e).derivative.natDegree:=by rw[sj,se]
 have jS:=fw2.jlK emb f rfl rfl h j (A73.unt emb).dl ⟨_,_,A73.bdT emb,(A73.unt emb).dy,by rw[A73.u0G,natDegree_C]⟩ (by omega) (by omega)
 have t:=bound _ (f.witness jS)
 omega
