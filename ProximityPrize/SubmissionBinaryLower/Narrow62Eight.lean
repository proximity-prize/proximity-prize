import ProximityPrize.SubmissionBinaryLower.NarrowPrefix67
import ProximityPrize.SubmissionBinaryLower.Joint32Lift71
import ProximityPrize.SubmissionBinaryLower.LevelBalance71
import ProximityPrize.SubmissionBinaryLower.HighLayer71
import ProximityPrize.SubmissionBinaryLower.CubeLayer71
import ProximityPrize.SubmissionBinaryLower.MassCancelG69
import ProximityPrize.SubmissionBinaryLower.GridPlusG69
import ProximityPrize.SubmissionBinaryLower.AffineRank71
set_option Elab.async false
set_option linter.all false
section UnitNarrow62Coord
section EarlierProof
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial
open scoped BigOperators Classical
variable {F:Type} [Field F]
theorem u2Q [CharP F 2] {a b:F[X]} (h:∃ x:F[X],a=x^256)
  (g:∃ y:F[X],b=y^256):∃ z:F[X],a+b=z^256:=by
 obtain ⟨x,rfl⟩:=h
 obtain ⟨y,rfl⟩:=g
 exact ⟨x+y,by rw [show (256:ℕ)=2^8 by decide,add_pow_char_pow _ _ 2]⟩
theorem kid [CharP F 2] {a b:F[X]} (h:∃ x:F[X],a=x^256)
  (g:∃ y:F[X],b=y^256):∃ z:F[X],a*b=z^256:=by
 obtain ⟨x,rfl⟩:=h
 obtain ⟨y,rfl⟩:=g
 exact ⟨x*y,by rw [mul_pow]⟩
theorem qMd {ι : Type} [Fintype ι] (w P : ι ->F[X])
  (nn:∀ j,P j ≠ 0)
  (sep:Function.Injective (fun j => (P j).natDegree % 256))
  (eq:(∑ j,(w j)^256*P j)=0):∀ j,w j=0:=by
 classical
 intro k
 by_contra n
 have ne:(Finset.univ.filter (fun i => w i ≠ 0)).Nonempty:=
  ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
 let deg:=fun i => ((w i)^256*P i).natDegree
 have md (i : ι) (h:w i ≠ 0):deg i % 256=(P i).natDegree % 256:=by
  unfold deg
  rw [natDegree_mul (pow_ne_zero _ h) (nn i),natDegree_pow]
  omega
 obtain ⟨i,hi,top⟩:=Finset.exists_max_image _ deg ne
 have wi:=(Finset.mem_filter.mp hi).2
 have e:=congrArg (fun f:F[X] => f.coeff (deg i)) eq
 rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at e
 ·exact (leadingCoeff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 256 wi) (nn i))) e
 ·intro j _ hji
  by_cases wj:w j=0
  ·simp [wj]
  apply coeff_eq_zero_of_natDegree_lt
  have le:=top j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)
  apply lt_of_le_of_ne le
  intro same
  exact hji (sep (by dsimp only;rw [← md j wj,← md i wi,same]))
 ·simp
set_option maxHeartbeats 1000000 in
theorem ki9 (a b c d e f g h i A B C D E G H J K:F[X])
  (nn: A≠0/\B≠0/\C≠0/\D≠0/\E≠0/\G≠0/\H≠0/\J≠0/\K≠0)
  (sep:Function.Injective (fun j:Fin 9 =>
   ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
     H.natDegree,J.natDegree,K.natDegree] j %256))
  (eq:a^256*A+b^256*B+c^256*C+d^256*D+e^256*E+f^256*G+g^256*H+h^256*J+i^256*K=0):
  a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by
 let P:Fin 9->F[X]:= ![A,B,C,D,E,G,H,J,K]
 let w:Fin 9->F[X]:= ![a,b,c,d,e,f,g,h,i]
 have nonzero:∀ j,P j ≠ 0:=by
  simp [P,Fin.forall_fin_succ]
  exact nn
 have distinct:Function.Injective (fun j => (P j).natDegree % 256):=by
  have ident:(fun j => (P j).natDegree % 256) =
      (fun j:Fin 9 => ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,
       G.natDegree,H.natDegree,J.natDegree,K.natDegree] j %256):=by
    funext j
    fin_cases j <;> rfl
  rw [ident]
  exact sep
 have total:(∑ j,(w j)^256*P j)=0:=by
  simpa [Fin.sum_univ_succ,w,P,add_assoc] using eq
 have h0:=qMd w P nonzero distinct total
 exact ⟨h0 0,h0 1,h0 2,h0 3,h0 4,h0 5,h0 6,h0 7,h0 8⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end EarlierProof
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
def ki4:List BF64:=[elt 0x9fcaaca98bd1cbf6,elt 0xc0a6fa78bedf3718,elt 0x30e62948d1877fd6,elt 0xef6b2696389f0332,elt 0xffb2ac7c62503ba8,elt 0x1e86fb378a075e3b,elt 0xc16cacf1da43f5b6]
def ki1:List BF64:=[elt 0x7919fa12e1a3015f,elt 0x9910191447275eaa,elt 0xf0c380f0cb30ae2c,elt 0x89a0cc02ee51e229,elt 0x6add5a34eb7de739,elt 0xf6080ed3f43af35]
def ki3:List BF64:=[elt 0xf38b005d24a16a99,elt 0xe44508cb81e8f2b9,elt 0x54216b89e4dd6a3c,elt 0x9bb78e05d16001ce,elt 0x725f8c58a7b32159]
def qLV:List BF64:=[elt 0x4b2b401e7086fa10,elt 0x6f05ec4574d4953e,elt 0x51e47c7bf67a2736,elt 0xad85cf4365b06112,elt 0x95528c0cbf09a791,elt 0xa0c9150814d29472]
def qLW:BF64:=elt 0xa20d7ac232404d90
def ki6:BF64:=elt 0x84e82c665595461e
def ki7:BF64:=elt 0x53e9be885817eb3
def qLX:List BF64:=[elt 0xc82075be007ffdae]
def qLY:BF64:=elt 0x17678c906595e007
def qLZ:BF64:=elt 0x88a7217c3afe2539
def qMa:List BF64:=[elt 0x81f822acbd5db42c,elt 0xa94204003fb67fbf,elt 0x3c6495f85f3f2d1c,elt 0xb8c651b25127c18b,elt 0xec3674ece640f440,elt 1]
def ki8:BF64:=elt 0x1c740c6c5c45162d
def ki5:BF64:=elt 0xfad144225d667a12
def ki2:BF64:=elt 0x5ba1ca98bf494101
def qMb:List BF64:=[elt 0xc955235d1cf7d43b,elt 0x854d1091297aaf7a,elt 0xaf8ff57814e5450f,elt 0x6124d8e3defd0090,elt 0xa0c675c8fb1cf773,elt 0x4f6466dd93a70b31,elt 1]
private theorem ai:sq low6 =
  plus (plus ki4 (scale ki7 low6)) (shift 8 qLX):=by decide +kernel
private theorem aj:sq ki4 =
  plus (plus qLV (scale qLY ki4)) (scale qLZ low6):=by decide +kernel
private theorem ak:high6 =
  plus (plus (plus ki1 (scale qLW low6)) (scale ki6 ki4)) (shift 8 qMa):=by decide +kernel
private theorem al:sq high6 =
  plus (plus (plus (plus ki3 (scale ki2 ki1)) (scale ki8 low6))
   (scale ki5 ki4)) (shift 8 qMb):=by decide +kernel
variable {F:Type} [Field F] [CharP F 2] [IsAlgClosed F]
private theorem a9 (z:F):∃ q:F[X],C z=q^256:=by
 obtain ⟨q,e⟩:=IsAlgClosed.exists_pow_nat_eq z (n:=256) (by decide)
 exact ⟨C q,by rw [← map_pow,e]⟩
theorem kib (η : BF64 →+* F) :
  let L:=linear η low6
  let R:=linear η high6
  ∃ T V W N a b j k m n c d g h u t:F[X],
  T.natDegree=64/\V.natDegree=32/\W.natDegree=16/\N.natDegree<=32/\
  a≠0/\b≠0/\(d-a*h)≠0/\a.natDegree=0/\b.natDegree=0/\d.natDegree=0/\
  g.natDegree=0/\h.natDegree=0/\(∃x,a=x^256)/\(∃x,b=x^256)/\
  (∃x,j=x^256)/\(∃x,k=x^256)/\(∃x,m=x^256)/\(∃x,n=x^256)/\
  (∃x,c=x^256)/\(∃x,d=x^256)/\(∃x,g=x^256)/\(∃x,h=x^256)/\
  (∃x,u=x^256)/\(∃x,t=x^256)/\
  L^2=T+j*L+k/\T^2=N+m*T+n*L+t/\
  R= V+a*L+b*T+c/\R^2= W+h*V+d*L+g*T+u/\
  T=linear η ki4/\
  V=linear η ki1/\
  W=linear η ki3/\
  N=linear η qLV/\
  a=C (η qLW)/\
  b=C (η ki6)/\
  j=C (η ki7)/\
  k=(linear η qLX)^256/\
  m=C (η qLY)/\
  n=C (η qLZ)/\
  c=(linear η qMa)^256/\
  d=C (η ki8)/\
  g=C (η ki5)/\
  h=C (η ki2)/\
  u=(linear η qMb)^256/\
  t=0:=by
 let σ : BF64 →+* F[X]:=C.comp η
 have nz {c:BF64} (n:c ≠ 0) : σ c ≠ 0:=
  C_ne_zero.mpr ((map_ne_zero η).mpr n)
 refine ⟨linear η ki4,linear η ki1,linear η ki3,linear η qLV,
  σ qLW,σ ki6,σ ki7,(linear η qLX)^256,σ qLY,σ qLZ,
  (linear η qMa)^256,σ ki8,σ ki5,σ ki2,(linear η qMb)^256,0,
  udv η ki4 6 (by decide) (by decide +kernel),
  udv η ki1 5 (by decide) (by decide +kernel),
  udv η ki3 4 (by decide) (by decide +kernel),
  ujC η qLV 5 (by decide),
  nz (by decide +kernel),nz (by decide +kernel),?_,
  natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,natDegree_C _,
  a9 _,a9 _,a9 _,⟨_,rfl⟩,a9 _,a9 _,⟨_,rfl⟩,
  a9 _,a9 _,a9 _,⟨_,rfl⟩,⟨0,by simp⟩,?_,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
 ·rw [← map_mul,← map_sub]
  exact nz (by decide +kernel)
 ·change (ucw.leval σ low6 Polynomial.X)^2=_
  rw [← ucw.lsq,ai,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lshift]
  rfl
 ·change (ucw.leval σ ki4 Polynomial.X)^2=_
  rw [← ucw.lsq,aj,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,add_zero]
  rfl
 ·change ucw.leval σ high6 Polynomial.X=_
  rw [ak,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lshift]
  rfl
 ·change (ucw.leval σ high6 Polynomial.X)^2=_
  rw [← ucw.lsq,al,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lplus,ucw.lscale,ucw.lscale,ucw.lscale,ucw.lshift]
  rfl
theorem qMe (η : BF64 →+* F) :
  let L:=linear η low6
  let R:=linear η high6
  ∃ T V W N a b j k m n c d g h u t:F[X],
  T.natDegree=64/\V.natDegree=32/\W.natDegree=16/\N.natDegree<=32/\
  a≠0/\b≠0/\(d-a*h)≠0/\a.natDegree=0/\b.natDegree=0/\d.natDegree=0/\
  g.natDegree=0/\h.natDegree=0/\(∃x,a=x^256)/\(∃x,b=x^256)/\
  (∃x,j=x^256)/\(∃x,k=x^256)/\(∃x,m=x^256)/\(∃x,n=x^256)/\
  (∃x,c=x^256)/\(∃x,d=x^256)/\(∃x,g=x^256)/\(∃x,h=x^256)/\
  (∃x,u=x^256)/\(∃x,t=x^256)/\
  L^2=T+j*L+k/\T^2=N+m*T+n*L+t/\
  R= V+a*L+b*T+c/\R^2= W+h*V+d*L+g*T+u:=by
 obtain ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss,_⟩:=kib η
 exact ⟨T,V,W,N,a,b,j,k,m,n,c,d,g,h,u,t,dt,dv,dw,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,ll,tt,rr,ss⟩
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Coord
section UnitNarrow62Grid
set_option maxRecDepth 9200
set_option maxHeartbeats 3200000
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
def udn (a:F[X]):= ∃ z:F[X],a=z^256
private theorem udn.add {a b:F[X]} (u:udn a) (v:udn b):udn (a+b):=
 u2Q u v
private theorem udn.sub {a b:F[X]} (u:udn a) (v:udn b):udn (a-b):=by
 rw [sub_eq_add_neg,CharTwo.neg_eq]
 exact u.add v
private theorem udn.mul {a b:F[X]} (u:udn a) (v:udn b):udn (a*b):=
 kid u v
private theorem udn.pow (a:F[X]):udn (a^256):=⟨a,rfl⟩
private theorem ao {a b c d e f g h i:F[X]}
  (pa:udn a) (pb:udn b) (pc:udn c) (pd:udn d) (pe:udn e)
  (pf:udn f) (pg:udn g) (ph:udn h) (pi:udn i)
  (A B C D E G H J K:F[X])
  (nn: A≠0/\B≠0/\C≠0/\D≠0/\E≠0/\G≠0/\H≠0/\J≠0/\K≠0)
  (sep:Function.Injective (fun j:Fin 9 =>
   ![A.natDegree,B.natDegree,C.natDegree,D.natDegree,E.natDegree,G.natDegree,
    H.natDegree,J.natDegree,K.natDegree] j %256))
  (eq:a*A+b*B+c*C+d*D+e*E+f*G+g*H+h*J+i*K=0):
  a=0/\b=0/\c=0/\d=0/\e=0/\f=0/\g=0/\h=0/\i=0:=by
 obtain ⟨a,rfl⟩:=pa
 obtain ⟨b,rfl⟩:=pb
 obtain ⟨c,rfl⟩:=pc
 obtain ⟨d,rfl⟩:=pd
 obtain ⟨e,rfl⟩:=pe
 obtain ⟨f,rfl⟩:=pf
 obtain ⟨g,rfl⟩:=pg
 obtain ⟨h,rfl⟩:=ph
 obtain ⟨i,rfl⟩:=pi
 obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=ki9 a b c d e f g h i A B C D E G H J K nn sep eq
 simp
private theorem av (q v w:ℕ) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
  (nw:w≠64) (ne:w≠v) (lt:w<v+64) :
  Function.Injective (fun j:Fin 9 =>
   ![q,q+128,q+64,q+v,q+w,q+192,q+128+v,q+128+w,q+64+max v w] j %256):=by
 let P:Fin 9->ℕ:=![0,128,64,v,w,192,128+v,128+w,64+max v w]
 have pi:Function.Injective P:=by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [P] <;> omega
 have bd (j:Fin 9):P j < 256:=by fin_cases j <;> simp [P] <;> omega
 have eq:![q,q+128,q+64,q+v,q+w,q+192,q+128+v,q+128+w,q+64+max v w] =
   fun j => q+P j:=by
  funext j
  fin_cases j <;> simp [P,add_assoc]
 intro i j h
 rw [eq] at h
 change (q+P i)%256=(q+P j)%256 at h
 have:=bd i
 have:=bd j
 apply pi
 omega
private theorem a7 {p:F[X]} {n:ℕ} (eq:p.natDegree=n) (h:0<n):p≠0:=by
 intro z;rw [z,natDegree_zero] at eq;omega
noncomputable section
private def a8 (T V N E b:F[X]):=T*(V*E)+b*N*E^2
private theorem am {E L T V W N a b D G:F[X]} {v w:ℕ}
  (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
  (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
  (dn:N.natDegree<=32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
  (nw:w≠64) (ne:w≠v) (lt:w<v+64)
  (an:a≠0) (bn:b≠0) (Dn:D≠0)
  (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
  {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈:F[X]}
  (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
  (p₃:udn x₃) (p₄:udn x₄) (p₅:udn x₅)
  (p₆:udn x₆) (p₇:udn x₇) (p₈:udn x₈)
  (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+x₃*(V*E)+x₄*W+
   x₅*(a*L*T*E^2+a8 T V N E b)+
   x₆*(a*L*(V*E)-b*a8 T V N E b)+
   x₇*(a*L*W-G*a8 T V N E b)+
   x₈*(a*(T*W+G*N*E^2)-D*a8 T V N E b)=0):
  x₀=0/\x₁=0/\x₂=0/\x₃=0/\x₄=0/\x₅=0/\x₆=0/\x₇=0/\x₈=0:=by
 have ln:=a7 dl (by decide)
 have tn:=a7 dt (by decide)
 have vn:=a7 dv (by omega)
 have wn:=a7 dw (by omega)
 have e2:=pow_ne_zero 2 en
 let U:=a8 T V N E b
 have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
 have d1:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul ln e2,d0,dl];omega
 have d2:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul tn e2,d0,dt];omega
 have d3:(V*E).natDegree=2*E.natDegree+v:=by rw[natDegree_mul vn en,dv];omega
 have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+32:=
  natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
 have du:U.natDegree=2*E.natDegree+64+v:=by
  have h:(T*(V*E)).natDegree=2*E.natDegree+64+v:=by
   rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3];omega
  have:=nlow b db
  unfold U a8
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
 have un:=a7 du (by omega)
 have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+192:=by
  have h:(a*L*T*E^2).natDegree=2*E.natDegree+192:=by
   rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
    natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl];omega
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
 have d6:(a*L*(V*E)-b*U).natDegree=2*E.natDegree+128+v:=by
  have h:(a*L*(V*E)).natDegree=2*E.natDegree+128+v:=by
   rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3];omega
  have low:=natDegree_mul_le (p:=b) (q:=U)
  exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
 have d7:(a*L*W-G*U).natDegree=2*E.natDegree+128+w:=by
  have h:(a*L*W).natDegree=2*E.natDegree+128+w:=by
   rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw];omega
  have low:=natDegree_mul_le (p:=G) (q:=U)
  exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
 have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=2*E.natDegree+64+max v w:=by
  have h:(T*W).natDegree=2*E.natDegree+64+w:=by rw[natDegree_mul tn wn,dt,dw];omega
  have:=nlow G dG
  have h':(T*W+G*N*E^2).natDegree=2*E.natDegree+64+w:=
   (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have ha:=natDegree_mul an (a7 h' (by omega))
  have hd:=natDegree_mul Dn un
  by_cases hv:v<w
  ·rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)];omega
 refine ao p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
  (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
  ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
   a7 d5 (by omega),a7 d6 (by omega),a7 d7 (by omega),a7 d8 (by omega)⟩ ?_ eq
 rw [d0,d1,d2,d3,dw,d5,d6,d7,d8]
 exact av _ _ _ vp vl wp wl nw ne lt
private theorem ap {E L T V W N a b D G:F[X]} {v w:ℕ}
  (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
  (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
  (dn:N.natDegree<=32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
  (nw:w≠64) (ne:w≠v) (lt:w<v+64)
  (an:a≠0) (bn:b≠0) (Dn:D≠0)
  (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
  (pa:udn a) (pb:udn b) (pD:udn D) (pG:udn G)
  {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
  (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
  (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
  (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
  (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+y₀*(V*E)+z₀*W+
   (b*y₁+a*y₂+G*z₁+D*z₂)*(L*T*E^2)+
   y₁*(L*(V*E))+y₂*a8 T V N E b+
   z₁*(L*W)+z₂*(T*W+G*N*E^2)=0):
  x₀=0/\x₁=0/\x₂=0/\y₀=0/\y₁=0/\y₂=0/\z₀=0/\z₁=0/\z₂=0:=by
 have pg:=(((pb.mul p₄).add (pa.mul p₅)).add (pG.mul p₇)).add (pD.mul p₈)
 have q:=am en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
  (pa.mul p₀) (pa.mul p₁) (pa.mul p₂) (pa.mul p₃) (pa.mul p₆) pg p₄ p₇ p₈ (by linear_combination a*eq)
 obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
 rw [r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
 exact ⟨(mul_eq_zero.mp r0).resolve_left an,(mul_eq_zero.mp r1).resolve_left an,
  (mul_eq_zero.mp r2).resolve_left an,(mul_eq_zero.mp r3).resolve_left an,r4,
  (mul_eq_zero.mp r).resolve_left an,(mul_eq_zero.mp r6).resolve_left an,r7,r8⟩
private theorem aq {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
  (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
  (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
  (dn:N.natDegree<=32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
  (nw:w≠64) (ne:w≠v) (lt:w<v+64)
  (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
  (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
  (dh:h.natDegree=0)
  (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
  (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
  (pu:udn u) (pt:udn t)
  (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
  (rv:R=V+(a*L+b*T+c)*E)
  (aI:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
  {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
  (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
  (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
  (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
  (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
  x₀=0/\x₁=0/\x₂=0/\y₀=0/\y₁=0/\y₂=0/\z₀=0/\z₁=0/\z₂=0:=by
 have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
 have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
 have pB:udn (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
 have pC:udn (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
 have A0:udn (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
  (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
 have A1:udn (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
  ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
 have A2:udn (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
  ((((p₂.add (pc.mul p₅)).add (pu.mul p₈)).add ((pb.mul p₃).add (pg.mul p₆))).add pB).add (pC.mul pm)
 have q:=ap en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dD dG
  pa pb (pd.sub (pa.mul ph)) (pg.sub (pb.mul ph)) A0 A1 A2
  (p₃.add (ph.mul p₆)) (p₄.add (ph.mul p₇)) (p₅.add (ph.mul p₈)) p₆ p₇ p₈ (by
   unfold a8
   rw [aI,rv] at eq
   linear_combination eq-(a*y₁+d*z₁)*E^2*ll-(b*y₂+g*z₂)*E^2*tt)
 obtain ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩:=q
 simp only[mul_zero,add_zero] at r3 r4 r5
 rw [r3] at r0
 simp only[r3,r4,r5,mul_zero,zero_mul,add_zero] at r0 r1 r2
 exact ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩
theorem qMc {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
  (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
  (dv:V.natDegree=E.natDegree+v) (dw:W.natDegree=2*E.natDegree+w)
  (dn:N.natDegree<=32) (vp:0<v) (vl:v<64) (wp:0<w) (wl:w<128)
  (nw:w≠64) (ne:w≠v) (lt:w<v+64)
  (an:a≠0) (bn:b≠0) (Dn:d-a*h≠0)
  (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
  (dh:h.natDegree=0)
  (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
  (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
  (pu:udn u) (pt:udn t)
  (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
  (rv:R=V+(a*L+b*T+c)*E)
  (aI:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
  (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
  (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
    x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
    x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
  x₀=0/\y₀=0/\z₀=0/\x₁=0/\y₁=0/\z₁=0/\x₂=0/\y₂=0/\z₂=0:=by
 have pw:=udn.pow (F:=F)
 have q:=aq en dl dt dv dw dn vp vl wp wl nw ne lt an bn Dn da db dd dg dh
  pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv aI
  ((pw x₀).add (pk.mul (pw x₂))) ((pw x₁).add (pj.mul (pw x₂))) (pw x₂)
  ((pw y₀).add (pk.mul (pw y₂))) ((pw y₁).add (pj.mul (pw y₂))) (pw y₂)
  ((pw z₀).add (pk.mul (pw z₂))) ((pw z₁).add (pj.mul (pw z₂))) (pw z₂) (by
   rw [ll] at rel
   linear_combination rel)
 obtain ⟨x0,x1,x2,y0,y1,y2,z0,z1,z2⟩:=q
 simp only [x2,y2,z2,mul_zero,add_zero] at x0 x1 y0 y1 z0 z1
 exact ⟨eq_zero_of_pow_eq_zero x0,eq_zero_of_pow_eq_zero y0,eq_zero_of_pow_eq_zero z0,
  eq_zero_of_pow_eq_zero x1,eq_zero_of_pow_eq_zero y1,eq_zero_of_pow_eq_zero z1,
  eq_zero_of_pow_eq_zero x2,eq_zero_of_pow_eq_zero y2,eq_zero_of_pow_eq_zero z2⟩
open ucw uoI
theorem kie [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
    (_lo:8192 < max (256*e.natDegree+128) (256*p.natDegree))
    (hi:max e.natDegree p.natDegree<=58)
    (bad8:p.natDegree≠e.natDegree+8) (bad16:p.natDegree≠e.natDegree+16)
    (bad32:p.natDegree≠e.natDegree+32)
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X])
    (rel:let L:=linear η low6;let r:=e*linear η high6+p
         a₀^256*e^2+b₀^256*r*e+c₀^256*r^2+
         a₁^256*L*e^2+b₁^256*L*r*e+c₁^256*L*r^2+
         a₂^256*L^2*e^2+b₂^256*L^2*r*e+c₂^256*L^2*r^2=0):
    a₀=0/\b₀=0/\c₀=0/\a₁=0/\b₁=0/\c₁=0/\a₂=0/\b₂=0/\c₂=0:=by
  obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
    dt,aL,aM,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
    ll,tt,rr,ss⟩:=qMe η
  let L:=linear η low6
  let R:=e*linear η high6+p
  have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
  let V:=e*V₀+p
  let W:=e^2*W₀+p^2-h*p*e
  let v:=max 32 (p.natDegree-e.natDegree)
  let w:=max 16 (2*p.natDegree-2*e.natDegree)
  have dv:V.natDegree=e.natDegree+v:=by
    have j:=natDegree_mul en (a7 aL (by decide))
    unfold V v
    by_cases a:p.natDegree<e.natDegree+32
    · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
  have dw:W.natDegree=2*e.natDegree+w:=by
    have j:=natDegree_mul (pow_ne_zero 2 en) (a7 aM (by decide))
    rw[natDegree_pow] at j
    have d0:=natDegree_pow p 2
    have low:=(natDegree_mul_le (p:=h*p) (q:=e)).trans (Nat.add_le_add natDegree_mul_le le_rfl)
    have x:(e^2*W₀+p^2).natDegree=2*e.natDegree+w:=by
      unfold w
      by_cases a:p.natDegree<e.natDegree+8
      · rw [natDegree_add_eq_left_of_natDegree_lt (by omega)];omega
      rw [natDegree_add_eq_right_of_natDegree_lt (by omega)];omega
    unfold W
    unfold w at *
    rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)];omega
  have rv:R=V+(a*L+b*T+c)*e:=by
    unfold R V L
    rw[rr]
    ring
  have aI:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
    unfold R W V L
    rw[add_pow_char _ _ 2,mul_pow,ss]
    ring
  exact qMc en dl dt dv dw dn (by unfold v;omega) (by unfold v;omega)
    (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold v w;omega)
    (by unfold v w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
    ll tt rv aI a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel
private theorem aw (q v w r:ℕ)
  (vp:q<v+32) (vl:v<q+64) (wp:q<w+32) (wl:w<q+128)
  (nw:w≠q+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
  (nv:v≠q) (nu:w≠q) (dr:r=w\/r=max v w) :
  Function.Injective (fun j:Fin 9 =>
   ![q,q+128,q+64,v,w,q+192,128+v,128+w,64+r] j %256):=by
 have dr0:q<r+32/\r<q+128/\r≠q/\r≠q+64/\w<r+64/\v<r+64/\r<w+64/\r<v+64:=by omega
 clear dr
 intro i j h
 fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
private theorem aA {E L T V W N a b D G:F[X]} {v w:ℕ}
  (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
  (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
  (dn:N.natDegree<=32) (vn:V≠0) (wn:W≠0)
  (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
  (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
  (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
  (an:a≠0) (bn:b≠0)
  (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
  {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈:F[X]}
  (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
  (p₃:udn x₃) (p₄:udn x₄) (p₅:udn x₅)
  (p₆:udn x₆) (p₇:udn x₇) (p₈:udn x₈)
  (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+x₃*(V*E)+x₄*W+
   x₅*(a*L*T*E^2+a8 T V N E b)+
   x₆*(a*L*(V*E)-b*a8 T V N E b)+
   x₇*(a*L*W-G*a8 T V N E b)+
   x₈*(a*(T*W+G*N*E^2)-D*a8 T V N E b)=0):
  x₀=0/\x₁=0/\x₂=0/\x₃=0/\x₄=0/\x₅=0/\x₆=0/\x₇=0/\x₈=0:=by
 have ln:=a7 dl (by decide)
 have tn:=a7 dt (by decide)
 have e2:=pow_ne_zero 2 en
 let U:=a8 T V N E b
 have d0:(E^2).natDegree=2*E.natDegree:=natDegree_pow E 2
 have d1:(L*E^2).natDegree=2*E.natDegree+128:=by rw[natDegree_mul ln e2,d0,dl]<;>omega
 have d2:(T*E^2).natDegree=2*E.natDegree+64:=by rw[natDegree_mul tn e2,d0,dt]<;>omega
 have d3:(V*E).natDegree=v:=by rw[natDegree_mul vn en,dv]<;>omega
 have nlow (c:F[X]) (hc:c.natDegree=0):(c*N*E^2).natDegree<=2*E.natDegree+32:=
  natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
 have du:U.natDegree=64+v:=by
  have h:(T*(V*E)).natDegree=64+v:=by
   rw[natDegree_mul tn (mul_ne_zero vn en),dt,d3]<;>omega
  have:=nlow b db
  unfold U a8
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
 have un:=a7 du (by omega)
 have d5:(a*L*T*E^2+U).natDegree=2*E.natDegree+192:=by
  have h:(a*L*T*E^2).natDegree=2*E.natDegree+192:=by
   rw[natDegree_mul (mul_ne_zero (mul_ne_zero an ln) tn) e2,
    natDegree_mul (mul_ne_zero an ln) tn,natDegree_mul an ln,d0,dt,da,dl]<;>omega
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
 have d6:(a*L*(V*E)-b*U).natDegree=128+v:=by
  have h:(a*L*(V*E)).natDegree=128+v:=by
   rw[natDegree_mul (mul_ne_zero an ln) (mul_ne_zero vn en),natDegree_mul an ln,da,dl,d3]<;>omega
  have low:=natDegree_mul_le (p:=b) (q:=U)
  exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
 have d7:(a*L*W-G*U).natDegree=128+w:=by
  have h:(a*L*W).natDegree=128+w:=by
   rw[natDegree_mul (mul_ne_zero an ln) wn,natDegree_mul an ln,da,dl,dw]<;>omega
  have low:=natDegree_mul_le (p:=G) (q:=U)
  exact (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h
 let r:=if D=0 then w else max v w
 have dr:r=w\/r=max v w:=by unfold r;split<;>simp
 have d8:(a*(T*W+G*N*E^2)-D*U).natDegree=64+r:=by
  have h:(T*W).natDegree=64+w:=by rw[natDegree_mul tn wn,dt,dw]<;>omega
  have:=nlow G dG
  have h':(T*W+G*N*E^2).natDegree=64+w:=
   (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans h
  have ha:=natDegree_mul an (a7 h' (by omega))
  by_cases Dn:D=0
  ·unfold r;rw [if_pos Dn,Dn,zero_mul,sub_zero]<;>omega
  unfold r;rw[if_neg Dn]
  have hd:=natDegree_mul Dn un
  by_cases hv:v<w
  ·rw[natDegree_sub_eq_left_of_natDegree_lt (by omega)]<;>omega
  rw[natDegree_sub_eq_right_of_natDegree_lt (by omega)]<;>omega
 refine ao p₀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ (E^2) (L*E^2) (T*E^2) (V*E) W
  (a*L*T*E^2+U) (a*L*(V*E)-b*U) (a*L*W-G*U) (a*(T*W+G*N*E^2)-D*U)
  ⟨e2,mul_ne_zero ln e2,mul_ne_zero tn e2,mul_ne_zero vn en,wn,
   a7 d5 (by omega),a7 d6 (by omega),a7 d7 (by omega),a7 d8 (by omega)⟩ ?_ eq
 rw [d5,d6,d7,d8,d1,d2,d3,dw,d0]
 exact aw _ _ _ _ vp vl wp wl nw ne lt nl nv nu dr
private theorem aB {E L T V W N a b D G:F[X]} {v w:ℕ}
  (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
  (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
  (dn:N.natDegree<=32) (vn:V≠0) (wn:W≠0)
  (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
  (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
  (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
  (an:a≠0) (bn:b≠0)
  (da:a.natDegree=0) (db:b.natDegree=0) (dD:D.natDegree=0) (dG:G.natDegree=0)
  (pa:udn a) (pb:udn b) (pD:udn D) (pG:udn G)
  {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
  (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
  (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
  (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
  (eq:x₀*E^2+x₁*(L*E^2)+x₂*(T*E^2)+y₀*(V*E)+z₀*W+
   (b*y₁+a*y₂+G*z₁+D*z₂)*(L*T*E^2)+
   y₁*(L*(V*E))+y₂*a8 T V N E b+
   z₁*(L*W)+z₂*(T*W+G*N*E^2)=0):
  x₀=0/\x₁=0/\x₂=0/\y₀=0/\y₁=0/\y₂=0/\z₀=0/\z₁=0/\z₂=0:=by
 have pg:=(((pb.mul p₄).add (pa.mul p₅)).add (pG.mul p₇)).add (pD.mul p₈)
 have q:=aA en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
  (pa.mul p₀) (pa.mul p₁) (pa.mul p₂) (pa.mul p₃) (pa.mul p₆) pg p₄ p₇ p₈ (by linear_combination a*eq)
 obtain ⟨r0,r1,r2,r3,r6,r,r4,r7,r8⟩:=q
 rw [r4,r7,r8,mul_zero,mul_zero,mul_zero,zero_add,add_zero,add_zero] at r
 exact ⟨(mul_eq_zero.mp r0).resolve_left an,(mul_eq_zero.mp r1).resolve_left an,
  (mul_eq_zero.mp r2).resolve_left an,(mul_eq_zero.mp r3).resolve_left an,r4,
  (mul_eq_zero.mp r).resolve_left an,(mul_eq_zero.mp r6).resolve_left an,r7,r8⟩
private theorem aC {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
  (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
  (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
  (dn:N.natDegree<=32) (vn:V≠0) (wn:W≠0)
  (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
  (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
  (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
  (an:a≠0) (bn:b≠0)
  (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
  (dh:h.natDegree=0)
  (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
  (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
  (pu:udn u) (pt:udn t)
  (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
  (rv:R=V+(a*L+b*T+c)*E)
  (aI:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
  {x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ z₂:F[X]}
  (p₀:udn x₀) (p₁:udn x₁) (p₂:udn x₂)
  (p₃:udn y₀) (p₄:udn y₁) (p₅:udn y₂)
  (p₆:udn z₀) (p₇:udn z₁) (p₈:udn z₂)
  (eq:(x₀+x₁*L+x₂*T)*E^2+(y₀+y₁*L+y₂*T)*R*E+(z₀+z₁*L+z₂*T)*R^2=0):
  x₀=0/\x₁=0/\x₂=0/\y₀=0/\y₁=0/\y₂=0/\z₀=0/\z₁=0/\z₂=0:=by
 have dD:(d-a*h).natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_sub_le _ _).trans (max_le dd.le (natDegree_mul_le.trans (by omega))))
 have dG:(g-b*h).natDegree=0:=Nat.eq_zero_of_le_zero
  ((natDegree_sub_le _ _).trans (max_le dg.le (natDegree_mul_le.trans (by omega))))
 have pB:udn (a*y₁+d*z₁):=(pa.mul p₄).add (pd.mul p₇)
 have pC:udn (b*y₂+g*z₂):=(pb.mul p₅).add (pg.mul p₈)
 have A0:udn (x₀+c*y₀+u*z₀+(a*y₁+d*z₁)*k+(b*y₂+g*z₂)*t):=
  (((p₀.add (pc.mul p₃)).add (pu.mul p₆)).add (pB.mul pk)).add (pC.mul pt)
 have A1:udn (x₁+c*y₁+u*z₁+(a*y₀+d*z₀)+(a*y₁+d*z₁)*j+(b*y₂+g*z₂)*n):=
  ((((p₁.add (pc.mul p₄)).add (pu.mul p₇)).add ((pa.mul p₃).add (pd.mul p₆))).add (pB.mul pj)).add (pC.mul pn)
 have A2:udn (x₂+c*y₂+u*z₂+(b*y₀+g*z₀)+(a*y₁+d*z₁)+(b*y₂+g*z₂)*m):=
  ((((p₂.add (pc.mul p₅)).add (pu.mul p₈)).add ((pb.mul p₃).add (pg.mul p₆))).add pB).add (pC.mul pm)
 have q:=aB en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dD dG
  pa pb (pd.sub (pa.mul ph)) (pg.sub (pb.mul ph)) A0 A1 A2
  (p₃.add (ph.mul p₆)) (p₄.add (ph.mul p₇)) (p₅.add (ph.mul p₈)) p₆ p₇ p₈ (by
   unfold a8
   rw [aI,rv] at eq
   linear_combination eq-(a*y₁+d*z₁)*E^2*ll-(b*y₂+g*z₂)*E^2*tt)
 obtain ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩:=q
 simp only[mul_zero,add_zero] at r3 r4 r5
 rw [r3] at r0
 simp only[r3,r4,r5,mul_zero,zero_mul,add_zero] at r0 r1 r2
 exact ⟨r0,r1,r2,r3,r4,r5,rfl,rfl,rfl⟩
theorem kif {E L T R V W N a b c d g h u j k m n t:F[X]} {v w:ℕ}
  (en:E≠0) (dl:L.natDegree=128) (dt:T.natDegree=64)
  (dv:V.natDegree+E.natDegree=v) (dw:W.natDegree=w)
  (dn:N.natDegree<=32) (vn:V≠0) (wn:W≠0)
  (vp:2*E.natDegree<v+32) (vl:v<2*E.natDegree+64) (wp:2*E.natDegree<w+32) (wl:w<2*E.natDegree+128)
  (nw:w≠2*E.natDegree+64) (ne:w≠v) (lt:w<v+64) (nl:v<w+64)
  (nv:v≠2*E.natDegree) (nu:w≠2*E.natDegree)
  (an:a≠0) (bn:b≠0)
  (da:a.natDegree=0) (db:b.natDegree=0) (dd:d.natDegree=0) (dg:g.natDegree=0)
  (dh:h.natDegree=0)
  (pa:udn a) (pb:udn b) (pj:udn j) (pk:udn k) (pm:udn m)
  (pn:udn n) (pc:udn c) (pd:udn d) (pg:udn g) (ph:udn h)
  (pu:udn u) (pt:udn t)
  (ll:L^2=T+j*L+k) (tt:T^2=N+m*T+n*L+t)
  (rv:R=V+(a*L+b*T+c)*E)
  (aI:R^2=W+h*(V*E)+(d*L+g*T+u)*E^2)
  (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂:F[X])
  (rel:x₀^256*E^2+y₀^256*R*E+z₀^256*R^2+
    x₁^256*L*E^2+y₁^256*L*R*E+z₁^256*L*R^2+
    x₂^256*L^2*E^2+y₂^256*L^2*R*E+z₂^256*L^2*R^2=0):
  x₀=0/\y₀=0/\z₀=0/\x₁=0/\y₁=0/\z₁=0/\x₂=0/\y₂=0/\z₂=0:=by
 have pw:=udn.pow (F:=F)
 have q:=aC en dl dt dv dw dn vn wn vp vl wp wl nw ne lt nl nv nu an bn da db dd dg dh
  pa pb pj pk pm pn pc pd pg ph pu pt ll tt rv aI
  ((pw x₀).add (pk.mul (pw x₂))) ((pw x₁).add (pj.mul (pw x₂))) (pw x₂)
  ((pw y₀).add (pk.mul (pw y₂))) ((pw y₁).add (pj.mul (pw y₂))) (pw y₂)
  ((pw z₀).add (pk.mul (pw z₂))) ((pw z₁).add (pj.mul (pw z₂))) (pw z₂) (by
   rw [ll] at rel
   linear_combination rel)
 obtain ⟨x0,x1,x2,y0,y1,y2,z0,z1,z2⟩:=q
 simp only [x2,y2,z2,mul_zero,add_zero] at x0 x1 y0 y1 z0 z1
 exact ⟨eq_zero_of_pow_eq_zero x0,eq_zero_of_pow_eq_zero y0,eq_zero_of_pow_eq_zero z0,
  eq_zero_of_pow_eq_zero x1,eq_zero_of_pow_eq_zero y1,eq_zero_of_pow_eq_zero z1,
  eq_zero_of_pow_eq_zero x2,eq_zero_of_pow_eq_zero y2,eq_zero_of_pow_eq_zero z2⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Grid
section UnitNarrow62Eight
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.umz
open Polynomial ucw
open scoped BigOperators Classical
variable {F:Type} [Field F] [CharP F 2]
noncomputable section
theorem kig (p:F[X]) (n:ℕ) :
 (p^2).coeff n=if 2 ∣ n then (p.coeff (n/2))^2 else 0:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
   rw [add_pow_char _ _ 2,coeff_add,hp,hq,coeff_add,add_pow_char _ _ 2]
   split <;>simp
 | monomial j x =>
   rw [← C_mul_X_pow_eq_monomial,mul_pow,←pow_mul,←map_pow,C_mul_X_pow_eq_monomial,
     C_mul_X_pow_eq_monomial]
   by_cases h:j*2=n
   · subst n
     simp [coeff_monomial,Finsupp.single_apply]
   · rw [coeff_monomial,Finsupp.single_apply,ite_eq_right h]
     split
     · rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (show j ≠ n/2 by omega)]
       simp
     · rfl
private def ab {K:Type} [Field K] (h w₀ w₁ w₂ w₃ w₄ : K):=
 (((w₀^2+h^2*w₁)^2+h^6*w₂)^2+h^14*w₃)^2+h^30*w₄
private theorem aD :
 ab ki2 (YKN ki3 0) (YKN ki3 1) (YKN ki3 2)
  (YKN ki3 3) (YKN ki3 4) ≠ 0:=by decide +kernel
private theorem aF (h x₀ x₁ x₂ x₃ : F) :
 ab h (h*x₀) (x₀^2+h*x₁) (x₁^2+h*x₂) (x₂^2+h*x₃) (x₃^2)=0:=by
 unfold ab
 have h1:(h*x₀)^2+h^2*(x₀^2+h*x₁)=h^3*x₁ :=by
  rw [mul_pow,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h2:(h^3*x₁)^2+h^6*(x₁^2+h*x₂)=h^7*x₂ :=by
  rw [mul_pow,←pow_mul,show 3*2=6 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 have h3:(h^7*x₂)^2+h^14*(x₂^2+h*x₃)=h^15*x₃ :=by
  rw [mul_pow,←pow_mul,show 7*2=14 by decide,mul_add,←add_assoc,CharTwo.add_self_eq_zero];ring
 rw [h1,h2,h3,mul_pow,←pow_mul,show 15*2=30 by decide,CharTwo.add_self_eq_zero]
private theorem aG (η : BF64 →+* F) (A:F[X]) (da:A.natDegree<=8) :
 0 < (linear η ki3+A^2-C (η ki2)*A).natDegree:=by
 by_contra! lo
 have step (n:ℕ) : η (YKN ki3 n)=(A^2).coeff (2^n) + η ki2*A.coeff (2^n):=by
  have hi:=coeff_eq_zero_of_natDegree_lt (lo.trans_lt (show 0 < 2^n by positivity))
  rw [coeff_sub,coeff_add,uek,coeff_C_mul] at hi
  have t:=eq_sub_of_add_eq (sub_eq_zero.mp hi)
  rw [t,sub_eq_add_neg,CharTwo.neg_eq,add_comm]
 have no:=(map_ne_zero η).mpr aD
 simp only [ab,map_add,map_mul,map_pow,step,kig] at no
 apply no
 norm_num [coeff_eq_zero_of_natDegree_lt (da.trans_lt (show 8<16 by decide))]
 exact aF _ _ _ _ _
theorem kih (A B e p:F[X]) (d:ℕ)
 (de:e≠0) (dp:p.natDegree<=e.natDegree+d) (hB:B.natDegree<=e.natDegree)
 (eq:B+e*A=p):A.natDegree<=d:=by
 by_cases an:A=0
 ·simp [an]
 have t:e*A=p-B:=eq_sub_of_add_eq' eq
 have h:=natDegree_sub_le p B
 rw [←t,natDegree_mul de an] at h
 omega
theorem kic (e p:F[X]) (he:0<e.natDegree) :
 ∃ A B:F[X],B.natDegree < e.natDegree/\B+e*A=p:=by
 exact ⟨p/e,p%e,natDegree_mod_lt p (by omega),EuclideanDomain.mod_add_div _ _⟩
private theorem aH (η : BF64 →+* F) {e p:F[X]} (he:0<e.natDegree)
 (dp:p.natDegree<=e.natDegree+8) :
 2*e.natDegree < (e^2*linear η ki3+p^2-C (η ki2)*p*e).natDegree:=by
 obtain ⟨A,B,bl,ef⟩:=kic e p he
 have en:e≠0:=by intro z;rw [z,natDegree_zero] at he;omega
 have da:=kih A B e p _ en dp bl.le ef
 have o:=aG η A da
 have nz:linear η ki3+A^2 - C (η ki2)*A ≠0:=by
  intro z;rw [z,natDegree_zero] at o;omega
 have h:=natDegree_mul (pow_ne_zero 2 en) nz
 rw [natDegree_pow] at h
 have t:(B^2-C (η ki2)*B*e).natDegree<=2*e.natDegree:=by
   apply (natDegree_sub_le _ _).trans
   rw [natDegree_pow]
   exact max_le (by omega) (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _) le_rfl).trans (by omega)))
 have eq:e^2*linear η ki3+p^2-C (η ki2)*p*e =
   e^2*(linear η ki3+A^2-C (η ki2)*A)+(B^2-C (η ki2)*B*e):=by
  rw [← ef,add_pow_char _ _ 2];ring
 rw [eq,natDegree_add_eq_left_of_natDegree_lt (by omega)]
 omega
theorem uAuI [IsAlgClosed F] (η:BF64 →+* F) {e p:F[X]} (en:e≠0) (_cop:IsCoprime p e)
  (lo:8192 < max (256*e.natDegree+128) (256*p.natDegree))
  (hi:max e.natDegree p.natDegree<=55)
  (gap:p.natDegree=e.natDegree+8)
  (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂:F[X])
  (rel:let L:=linear η low6;let r:=e*linear η high6+p
    a₀^256*e^2+b₀^256*r*e+c₀^256*r^2+
    a₁^256*L*e^2+b₁^256*L*r*e+c₁^256*L*r^2+
    a₂^256*L^2*e^2+b₂^256*L^2*r*e+c₂^256*L^2*r^2=0):
  a₀=0/\b₀=0/\c₀=0/\a₁=0/\b₁=0/\c₁=0/\a₂=0/\b₂=0/\c₂=0:=by
 obtain ⟨T,V₀,W₀,N,a,b,j,k,m,n,c,d,g,h,u,t,
  dt,aJ,dw0,dn,an,bn,Dn,da,db,dd,dg,dh,pa,pb,pj,pk,pm,pn,pc,pd,pg,ph,pu,pt,
  ll,tt,rr,ss,_,_,w₀,_,_,_,_,_,_,_,_,_,_,h₀,_⟩:=kib η
 let L:=linear η low6
 let R:=e*linear η high6+p
 have dl:L.natDegree=128:=udv η low6 7 ujt.1 ujt.2
 let V:=e*V₀+p
 let W:=e^2*W₀+p^2-h*p*e
 have nz:V₀≠0:=by intro z;rw [z,natDegree_zero] at aJ;omega
 have dv:V.natDegree=e.natDegree+32:=by
  have k:=natDegree_mul en nz
  unfold V
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega)]
  omega
 have low:2*e.natDegree < W.natDegree:=by
  unfold W
  rw [w₀,h₀]
  exact aH η (by omega) gap.le
 have high:W.natDegree<=2*e.natDegree+16:=by
  apply (natDegree_sub_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le
   (natDegree_mul_le.trans (by rw [natDegree_pow];omega)) (by rw [natDegree_pow];omega))) ?_
  exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans (by omega))
 let w:=W.natDegree-2*e.natDegree
 have dw:W.natDegree=2*e.natDegree+w:=by unfold w;omega
 have rv:R=V+(a*L+b*T+c)*e:=by
  unfold R V L
  rw[rr]
  ring
 have aI:R^2=W+h*(V*e)+(d*L+g*T+u)*e^2:=by
  unfold R W V L
  rw[add_pow_char _ _ 2,mul_pow,ss]
  ring
 exact qMc en dl dt dv dw dn (by decide) (by decide)
  (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
  (by unfold w;omega) an bn Dn da db dd dg dh pa pb pj pk pm pn pc pd pg ph pu pt
  ll tt rv aI a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ rel
end
end ProximityPrize.SubmissionBinaryLower.ucG.umz
end UnitNarrow62Eight
