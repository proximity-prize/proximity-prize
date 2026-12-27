import ProximityPrize.SubmissionBinaryLower.TEdgePoint70
import ProximityPrize.SubmissionBinaryLower.TMovePoint69
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430 B6430Wall1R B6407NativePlace
structure Rate73 where
  K : ℤ
  R : ℤ
  W : ℤ
  E : ℤ
  G : ℤ
  I : ℤ
  V : ℤ
  L : ℤ
  M : ℤ
  P : ℤ
  C : ℤ
  extra : ℤ
def Rate73.val (q : Rate73) (k r w e g i v d cash c x : ℤ) : ℤ :=
  q.K*k+q.R*r+q.W*w+q.E*e+q.G*g+q.I*i+q.V*v+q.L*d+
  q.M*(if 0<g then e else 0)+q.P*cash+q.C*c+q.extra*x
def Rate73.due (q : Rate73) (db dp : ℤ) : ℤ :=
  (2*q.K+q.R-q.W)*db+(q.K+q.R)*dp
def rate73a : Rate73 := ⟨20,20,-4,-9,-20,42,-50,20,0,0,0,0⟩
def rate73b : Rate73 := ⟨9,40,9,0,-40,248,0,40,0,9,0,0⟩
def rate73c : Rate73 := ⟨9,40,9,0,-40,100,0,40,0,8,0,0⟩
def rate73d : Rate73 := ⟨0,200,0,-120,-120,250,-244,80,0,5,60,20⟩
def rate73e : Rate73 := ⟨0,2800,0,-2800,-1650,3500,-3416,1100,0,70,825,275⟩
def rate73f : Rate73 := ⟨0,2240,0,-2240,-1350,2800,-2240,900,2240,56,675,225⟩
def rate73g : Rate73 := ⟨0,44800,0,-44800,-26634,56000,-54656,17756,0,1120,13317,4439⟩
def rate73h : Rate73 := ⟨0,600,0,-600,-359,740,-725,240,0,11,180,42⟩
def Eligible73 (q : Rate73) (j l : ℕ) : Prop :=
  (l+3≤j ∧ ((l=2 ∧ q=rate73a) ∨ (l=3 ∧ q=rate73b) ∨
     (4≤l ∧ q=rate73c))) ∨
  (l+2=j ∧ ((l=3 ∧ q=rate73d) ∨ (l=4 ∧ q=rate73e) ∨
     (l=5 ∧ (q=rate73f ∨ q=rate73g)) ∨ (6≤l ∧ q=rate73h)))


private structure Common73 (i v k r w e a h d cash : ℤ) : Prop where
 ii:0≤ i
 vn:0≤v
 iv:i+v≤1
 en:0≤e
 eu:e≤1
 rn:0≤r
 er:(r-e)%2=0
 an:0≤a
 ki:0≤k+i
 so:w+4*v≤2*k+3*i
 cn:0≤cash
 fl:8*k-4*w-34-31*i+a+e≤cash
 dl:-h≤d

private def Site73 (edge : Bool) (i v k r w e g a h d c x : ℤ) : Prop :=
 let T:=k-r+w
 (g=0 ∧ (i=1 ∨ v=1 → e=0) ∧ w≤r+i ∧ -i≤k+w ∧
   (v=1 → 2≤r ∧ w≤0 ∧ 1≤k+w) ∧
   (0≤d ∨ T≤ -h ∨ (if edge then 3*h≤T ∨ T=h ∧ 4*h≤x else h≤T))) ∨
 (0<g ∧ v≤e ∧
  (if edge then (g=4*h ∨ g=8*h ∧ g≤c ∨ 12*h≤g) ∧ g-4*h≤c else g=8*h ∨ 16*h≤g) ∧
  ((g≤r ∧ w≤2*r+i ∧ (2*g≤w+r ∨ 2*g≤r+i)) ∨
   (k=r-w ∧ g≤r+i+d ∧ 0≤d ∧ (v=1 → 3≤r) ∧
     (if edge ∧ g=4*h then
       6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h)
      else g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i)) ∨
   (w=2*g+a-r ∧ w≤2*r+i-4*v ∧ 5*w≤4*g+4*r-2*e+5*i+2 ∧ (v=1 → a=1) ∧
     (if edge then g=4*h → 0≤d ∨ T≤h ∨ T=5*h ∨ 9*h≤T
      else 0≤d ∨ T≤9*h ∨ 11*h≤T))))

private theorem local_a4 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 false i v k r w e g a h d c x)
    (hh:h=4) (hd:4∣d) (ht:4∣k-r+w) (hg:32∣g) :
    0 ≤ rate73a.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73a,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,rn,so,re,gz,kw,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,so,gz,nv,p,tr1,tr3]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·have s2:e≤0 ∨ 1≤e:=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,ki,dl,gz,kw,p,s1,s2]
    ·have s3:r≤3 ∨ 5≤r:=by omega
     rcases s3 with s3|s3
     ·linarith only [hh,kw,ni,p,s2,s3]
     ·linarith only [ii,ki,so,dl,hh,gz,nv,s2,s3]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,so,dl,gz,nv,p,tr3]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,rn,dl,re,gz,wi,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,dl,gz,nv,p,tr1,tr2]
 ·simp only [Rate73.val,rate73a,if_pos gp]
  have gl:8*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  rcases alt with p|p
  ·linarith only [ii,iv,eu,so,dl,hh,gl,ge,p]
  ·linarith only [ii,iv,eu,ki,so,dl,hh,gl,p]
 ·simp only [Rate73.val,rate73a,if_pos gp]
  have gl:8*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  rcases extra with p|⟨p,px⟩|p
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,so,re,ve,ke,p,s1]
   ·have vt:=vl (by omega)
    linarith only [ii,iv,eu,so,ke,p,vt]
  ·have s1:e≤0 ∨ 1≤e:=by omega
   rcases s1 with s1|s1
   ·linarith only [iv,so,hh,ve,ke,bd,px,s1]
   ·have s2:r≤3 ∨ 5≤r:=by omega
    rcases s2 with s2|s2
    ·linarith only [iv,eu,so,hh,ke,bd,px,s2]
    ·linarith only [ii,iv,eu,so,hh,ke,p,s2]
  ·linarith only [ii,iv,eu,so,hh,ke,bd,p]
 ·simp only [Rate73.val,rate73a,if_pos gp]
  have gl:8*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  rcases extra with p|p|p
  ·linarith only [ii,vn,eu,an,so,hh,gl,we,up,p]
  ·have s1:e≤0 ∨ 1≤e:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,vn,an,so,dl,gl,we,p,s1]
   ·have s2:r≤23 ∨ 25≤r:=by omega
    rcases s2 with s2|s2
    ·linarith only [vn,iv,an,so,hh,gl,we,p,s2]
    ·rcases size with sm|sm
     ·have s4:v≤0 ∨ 1≤v:=by omega
      rcases s4 with s4|s4
      ·linarith only [ii,eu,an,so,dl,hh,we,s2,sm,s4]
      ·have vt:=av (by omega)
       linarith only [ii,eu,so,dl,gl,we,p,s4,vt]
     ·linarith only [ii,vn,eu,an,so,dl,hh,we,p,sm]
  ·rcases size with sm|sm
   ·have s2:e≤0 ∨ 1≤e:=by omega
    rcases s2 with s2|s2
    ·have s3:r≤20 ∨ 22≤r:=by omega
     rcases s3 with s3|s3
     ·linarith only [vn,iv,an,hh,gl,we,up,s3]
     ·have s4:k≤22 ∨ 23≤k:=by omega
      rcases s4 with s4|s4
      ·linarith only [dl,hh,ve,cap,p,sm,s2,s3,s4]
      ·linarith only [ii,dl,hh,ve,cap,sm,s2,s3,s4]
    ·have s3:r≤21 ∨ 23≤r:=by omega
     rcases s3 with s3|s3
     ·linarith only [vn,eu,an,dl,hh,gl,we,up,p,s3]
     ·have s4:v≤0 ∨ 1≤v:=by omega
      rcases s4 with s4|s4
      ·linarith only [ii,dl,hh,cap,p,sm,s2,s3,s4]
      ·linarith only [ii,eu,so,dl,hh,up,p,sm,s4]
   ·have s2:(k-r+w)≤84 ∨ 88≤(k-r+w):=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,vn,eu,an,so,dl,hh,we,sm,s2]
    ·have s3:g≤64 ∨ 96≤g:=by omega
     rcases s3 with s3|s3
     ·linarith only [ii,vn,eu,dl,hh,up,cap,s2,s3]
     ·linarith only [ii,vn,eu,an,so,dl,hh,we,up,s3]

private theorem local_b8 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 false i v k r w e g a h d c x)
    (hh:h=8) :
    0 ≤ rate73b.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73b,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p
  ·linarith only [ii,rn,cn,gz,kw,p]
  ·linarith only [ii,cn,dl,gz,kw,p]
  ·have s1:i≤0 ∨ 1≤ i:=by omega
   rcases s1 with s1|s1
   ·linarith only [en,rn,an,fl,dl,hh,gz,wi,p,s1]
   ·linarith only [rn,cn,dl,hh,gz,p,s1]
 ·simp only [Rate73.val,rate73b,if_pos gp]
  have gl:8*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  rcases alt with p|p
  ·linarith only [ii,vn,so,cn,dl,hh,gl,ge,p]
  ·linarith only [ii,en,an,ki,cn,fl,dl,hh,gl,p]
 ·simp only [Rate73.val,rate73b,if_pos gp]
  have gl:8*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  linarith only [ii,rn,cn,ke,bd]
 ·simp only [Rate73.val,rate73b,if_pos gp]
  have gl:8*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  rcases extra with p|p|p
  ·linarith only [ii,vn,an,so,cn,hh,gl,we,up,p]
  ·linarith only [ii,vn,an,so,cn,dl,hh,gl,we,p]
  ·rcases size with sm|sm
   ·linarith only [ii,vn,an,cn,dl,hh,we,up,p,sm]
   ·linarith only [ii,vn,an,so,cn,dl,hh,we,up,sm]

private theorem local_c16 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 false i v k r w e g a h d c x)
    (hh:16≤h) :
    0 ≤ rate73c.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73c,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p
  ·linarith only [ii,rn,cn,gz,kw,p]
  ·linarith only [ii,cn,dl,gz,kw,p]
  ·linarith only [vn,iv,en,rn,an,fl,dl,hh,gz,wi,p]
 ·simp only [Rate73.val,rate73c,if_pos gp]
  have gl:8*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  rcases size with sm|sm
  ·rcases alt with p|p
   ·linarith only [ii,vn,so,cn,dl,hh,gl,ge,p]
   ·linarith only [vn,iv,en,an,ki,cn,fl,dl,hh,gl,p]
  ·rcases alt with p|p
   ·linarith only [ii,vn,so,cn,dl,hh,ge,sm,p]
   ·linarith only [vn,iv,en,an,ki,cn,fl,dl,hh,sm,p]
 ·simp only [Rate73.val,rate73c,if_pos gp]
  have gl:8*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  linarith only [ii,rn,cn,ke,bd]
 ·simp only [Rate73.val,rate73c,if_pos gp]
  have gl:8*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  rcases size with sm|sm
  ·rcases extra with p|p|p
   ·linarith only [ii,vn,an,so,cn,hh,gl,we,up,p]
   ·linarith only [ii,vn,an,so,cn,dl,hh,gl,we,p]
   ·linarith only [vn,en,an,cn,fl,dl,hh,we,up,sm,p]
  ·linarith only [ii,vn,an,so,cn,dl,hh,we,up,sm]

private theorem local_d8 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 true i v k r w e g a h d c x)
    (hh:h=8) (cc:0≤c) (xx:0≤x) :
    0 ≤ rate73d.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73d,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p|⟨p,px⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,rn,cn,re,cc,xx,gz,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,cn,cc,xx,gz,nv,p,tr1]
  ·linarith only [ii,iv,cn,dl,hh,cc,xx,gz,kw,nv,p]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,rn,an,fl,dl,re,hh,cc,xx,gz,wi,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,an,fl,dl,hh,cc,xx,gz,nv,p,tr1,tr2]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,rn,an,fl,dl,re,hh,cc,gz,wi,p,px,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,an,fl,dl,hh,cc,gz,nv,p,px,tr1,tr2]
 ·simp only [Rate73.val,rate73d,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  linarith only [ii,iv,eu,cn,dl,hh,cc,xx,gl,ge]
 ·simp only [Rate73.val,rate73d,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  have small:g=4*h → 6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h):=by intro he;simpa [he] using extra
  have big:8*h≤g → g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i:=by intro he;simpa [show g≠4*h by omega] using extra
  have ex:g=4*h ∧ (6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h)) ∨ 8*h≤g ∧ (g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i):=by by_cases he:g=4*h;exact .inl ⟨he,small he⟩;exact .inr ⟨by omega,big (by omega)⟩
  rcases ex with ⟨gm,p|⟨pm,p|p⟩⟩|⟨gm,p|⟨p,px⟩|p⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,xx,ve,fee,gm,p,s1]
   ·have vt:=vl (by omega)
    linarith only [ii,iv,eu,cn,xx,fee,gm,p,vt]
  ·linarith only [ii,iv,eu,an,so,cn,hh,cc,xx,gl,ke,pm,p]
  ·linarith only [ii,iv,eu,cn,hh,cc,xx,gl,bd,p]
  ·rcases size with sm|⟨sm,tw⟩|sm
   ·linarith only [hh,gm,sm]
   ·linarith only [ii,iv,cn,re,hh,xx,ve,gm,p,tw]
   ·have s2:v≤0 ∨ 1≤v:=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,cn,re,xx,ve,fee,p,sm,s2]
    ·have vt:=vl (by omega)
     linarith only [ii,iv,eu,cn,xx,fee,p,sm,vt]
  ·rcases size with sm|⟨sm,tw⟩|sm
   ·linarith only [hh,gm,sm]
   ·linarith only [ii,iv,eu,cn,hh,xx,bd,gm,px,tw]
   ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,px,sm]
  ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,gm,p]
 ·simp only [Rate73.val,rate73d,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  have ex:8*h≤g ∨ 0≤d ∨ k-r+w≤h ∨ k-r+w=5*h ∨ 9*h≤k-r+w:=by by_cases he:g=4*h;exact .inr (extra he);left;omega
  rcases ex with p|p|p|p|p
  ·linarith only [ii,vn,eu,an,cn,dl,hh,xx,fee,we,up,p]
  ·linarith only [ii,vn,eu,an,cn,hh,cc,xx,gl,we,up,p]
  ·linarith only [ii,iv,eu,an,so,cn,dl,hh,cc,xx,gl,we,p]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·have s2:e≤0 ∨ 1≤e:=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,an,so,cn,dl,cc,xx,gl,we,p,s1,s2]
    ·have s3:r≤21 ∨ 23≤r:=by omega
     rcases s3 with s3|s3
     ·linarith only [vn,iv,an,so,hh,gl,we,p,s3]
     ·rcases size with sm|⟨sm,tw⟩|sm
      ·linarith only [ii,eu,cn,dl,hh,xx,fee,s1,s3,sm]
      ·linarith only [ii,eu,an,so,cn,dl,hh,xx,we,p,s1,sm,tw]
      ·linarith only [ii,eu,an,so,cn,dl,hh,xx,fee,we,p,s1,sm]
   ·have vt:=av (by omega)
    have s3:e≤0 ∨ 1≤e:=by omega
    rcases s3 with s3|s3
    ·linarith only [ve,s1,s3]
    ·have s4:r≤23 ∨ 25≤r:=by omega
     rcases s4 with s4|s4
     ·linarith only [iv,so,hh,gl,we,p,s1,vt,s4]
     ·linarith only [ii,iv,eu,so,cn,dl,hh,xx,fee,we,p,vt,s4]
  ·linarith only [vn,iv,eu,an,fl,dl,hh,cc,xx,fee,we,up,p]

private theorem local_e16 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 true i v k r w e g a h d c x)
    (hh:h=16) (cc:0≤c) (xx:0≤x) :
    0 ≤ rate73e.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73e,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p|⟨p,px⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,cc,xx,gz,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,cn,cc,xx,gz,nv,p,tr1]
  ·linarith only [ii,iv,cn,dl,hh,cc,xx,gz,kw,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,xx,gz,wi,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,gz,wi,nv,p,px]
 ·simp only [Rate73.val,rate73e,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  linarith only [ii,iv,eu,cn,dl,hh,cc,xx,gl,ge]
 ·simp only [Rate73.val,rate73e,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  have small:g=4*h → 6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h):=by intro he;simpa [he] using extra
  have big:8*h≤g → g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i:=by intro he;simpa [show g≠4*h by omega] using extra
  have ex:g=4*h ∧ (6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h)) ∨ 8*h≤g ∧ (g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i):=by by_cases he:g=4*h;exact .inl ⟨he,small he⟩;exact .inr ⟨by omega,big (by omega)⟩
  rcases ex with ⟨gm,p|⟨pm,p|p⟩⟩|⟨gm,p|⟨p,px⟩|p⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,xx,fee,gm,p,s1]
   ·have vt:=vl (by omega)
    linarith only [ii,iv,eu,cn,xx,fee,gm,p,vt]
  ·linarith only [ii,iv,eu,an,so,cn,hh,cc,xx,gl,ke,pm,p]
  ·linarith only [ii,iv,eu,cn,hh,cc,xx,gl,bd,p]
  ·rcases size with sm|⟨sm,tw⟩|sm
   ·linarith only [hh,gm,sm]
   ·linarith only [ii,iv,cn,re,hh,xx,gm,p,tw]
   ·have s2:v≤0 ∨ 1≤v:=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,cn,re,xx,fee,p,sm,s2]
    ·have vt:=vl (by omega)
     linarith only [ii,iv,eu,cn,xx,fee,p,sm,vt]
  ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,gm,px]
  ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,gm,p]
 ·simp only [Rate73.val,rate73e,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  have ex:8*h≤g ∨ 0≤d ∨ k-r+w≤h ∨ k-r+w=5*h ∨ 9*h≤k-r+w:=by by_cases he:g=4*h;exact .inr (extra he);left;omega
  rcases ex with p|p|p|p|p
  ·linarith only [ii,vn,eu,an,cn,dl,hh,xx,fee,we,up,p]
  ·linarith only [ii,vn,eu,an,cn,hh,cc,xx,gl,we,up,p]
  ·linarith only [ii,iv,eu,an,so,cn,dl,hh,cc,xx,gl,we,p]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·have s2:e≤0 ∨ 1≤e:=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,an,so,cn,dl,hh,cc,xx,gl,we,p,s1,s2]
    ·have s3:r≤43 ∨ 45≤r:=by omega
     rcases s3 with s3|s3
     ·linarith only [vn,iv,an,so,hh,gl,we,p,s3]
     ·rcases size with sm|⟨sm,tw⟩|sm
      ·linarith only [ii,eu,cn,dl,hh,xx,fee,s1,s3,sm]
      ·linarith only [ii,eu,an,so,cn,dl,hh,xx,we,p,s1,sm,tw]
      ·linarith only [ii,eu,an,so,cn,dl,hh,xx,fee,we,p,s1,sm]
   ·have vt:=av (by omega)
    have s3:e≤0 ∨ 1≤e:=by omega
    rcases s3 with s3|s3
    ·linarith only [ve,s1,s3]
    ·have s4:r≤45 ∨ 47≤r:=by omega
     rcases s4 with s4|s4
     ·linarith only [iv,so,hh,gl,we,p,s1,vt,s4]
     ·linarith only [ii,iv,eu,so,cn,dl,hh,xx,fee,we,p,vt,s4]
  ·linarith only [vn,iv,eu,an,fl,dl,hh,cc,xx,fee,we,up,p]

private theorem local_f32 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 true i v k r w e g a h d c x)
    (hh:h=32) (cc:0≤c) (xx:0≤x) :
    0 ≤ rate73f.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73f,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p|⟨p,px⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,cc,xx,gz,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,cn,cc,xx,gz,nv,p,tr1]
  ·linarith only [ii,cn,dl,hh,cc,xx,gz,kw,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,xx,gz,wi,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,gz,wi,nv,p,px]
 ·simp only [Rate73.val,rate73f,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  linarith only [ii,iv,cn,dl,hh,cc,xx,gl,ge]
 ·simp only [Rate73.val,rate73f,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  have small:g=4*h → 6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h):=by intro he;simpa [he] using extra
  have big:8*h≤g → g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i:=by intro he;simpa [show g≠4*h by omega] using extra
  have ex:g=4*h ∧ (6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h)) ∨ 8*h≤g ∧ (g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i):=by by_cases he:g=4*h;exact .inl ⟨he,small he⟩;exact .inr ⟨by omega,big (by omega)⟩
  rcases ex with ⟨gm,p|⟨pm,p|p⟩⟩|⟨gm,p|⟨p,px⟩|p⟩
  ·linarith only [ii,cn,re,xx,ve,fee,gm,p]
  ·linarith only [ii,iv,an,so,cn,hh,cc,xx,gl,ke,pm,p]
  ·linarith only [ii,iv,cn,hh,cc,xx,gl,bd,p]
  ·rcases size with sm|⟨sm,tw⟩|sm
   ·linarith only [hh,gm,sm]
   ·linarith only [ii,cn,re,hh,xx,ve,gm,p,tw]
   ·linarith only [ii,cn,re,xx,ve,fee,p,sm]
  ·linarith only [ii,iv,cn,hh,xx,fee,bd,gm,px]
  ·linarith only [ii,iv,cn,hh,xx,fee,bd,gm,p]
 ·simp only [Rate73.val,rate73f,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  have ex:8*h≤g ∨ 0≤d ∨ k-r+w≤h ∨ k-r+w=5*h ∨ 9*h≤k-r+w:=by by_cases he:g=4*h;exact .inr (extra he);left;omega
  rcases ex with p|p|p|p|p
  ·linarith only [ii,vn,an,cn,dl,hh,xx,fee,we,up,p]
  ·linarith only [ii,vn,an,cn,hh,cc,xx,gl,we,up,p]
  ·linarith only [ii,iv,an,so,cn,dl,hh,cc,xx,gl,we,p]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·have s2:e≤0 ∨ 1≤e:=by omega
    rcases s2 with s2|s2
    ·have s3:r≤88 ∨ 90≤r:=by omega
     rcases s3 with s3|s3
     ·linarith only [vn,iv,an,so,hh,gl,we,p,s3]
     ·rcases size with sm|⟨sm,tw⟩|sm
      ·linarith only [ii,cn,dl,hh,xx,fee,s1,s3,sm]
      ·linarith only [ii,an,so,cn,dl,hh,xx,we,p,s1,sm,tw]
      ·linarith only [ii,an,so,cn,dl,hh,xx,fee,we,p,s1,sm]
    ·have s3:r≤89 ∨ 91≤r:=by omega
     rcases s3 with s3|s3
     ·linarith only [vn,an,so,cn,dl,hh,cc,xx,gl,we,p,s3]
     ·linarith only [ii,an,so,cn,dl,hh,xx,fee,we,p,s1,s3]
   ·have vt:=av (by omega)
    linarith only [ii,iv,so,cn,dl,hh,cc,xx,gl,we,p,vt]
  ·linarith only [vn,iv,en,an,fl,dl,hh,cc,xx,fee,we,up,p]

private theorem local_g32 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 true i v k r w e g a h d c x)
    (hh:h=32) (cc:0≤c) (xx:0≤x) :
    0 ≤ rate73g.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73g,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p|⟨p,px⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,cc,xx,gz,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,cn,cc,xx,gz,nv,p,tr1]
  ·linarith only [ii,iv,cn,dl,hh,cc,xx,gz,kw,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,xx,gz,wi,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,gz,wi,nv,p,px]
 ·simp only [Rate73.val,rate73g,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  linarith only [ii,iv,eu,cn,dl,hh,cc,xx,gl,ge]
 ·simp only [Rate73.val,rate73g,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  have small:g=4*h → 6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h):=by intro he;simpa [he] using extra
  have big:8*h≤g → g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i:=by intro he;simpa [show g≠4*h by omega] using extra
  have ex:g=4*h ∧ (6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h)) ∨ 8*h≤g ∧ (g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i):=by by_cases he:g=4*h;exact .inl ⟨he,small he⟩;exact .inr ⟨by omega,big (by omega)⟩
  rcases ex with ⟨gm,p|⟨pm,p|p⟩⟩|⟨gm,p|⟨p,px⟩|p⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,xx,fee,gm,p,s1]
   ·have vt:=vl (by omega)
    linarith only [ii,iv,eu,cn,xx,fee,gm,p,vt]
  ·linarith only [ii,iv,eu,an,so,cn,hh,cc,xx,gl,ke,pm,p]
  ·linarith only [ii,iv,eu,cn,hh,cc,xx,gl,bd,p]
  ·rcases size with sm|⟨sm,tw⟩|sm
   ·linarith only [hh,gm,sm]
   ·linarith only [ii,iv,cn,re,hh,xx,gm,p,tw]
   ·have s2:v≤0 ∨ 1≤v:=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,cn,re,xx,fee,p,sm,s2]
    ·have vt:=vl (by omega)
     linarith only [ii,iv,eu,cn,xx,fee,p,sm,vt]
  ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,gm,px]
  ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,gm,p]
 ·simp only [Rate73.val,rate73g,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  have ex:8*h≤g ∨ 0≤d ∨ k-r+w≤h ∨ k-r+w=5*h ∨ 9*h≤k-r+w:=by by_cases he:g=4*h;exact .inr (extra he);left;omega
  rcases ex with p|p|p|p|p
  ·linarith only [ii,vn,eu,an,cn,dl,hh,xx,fee,we,up,p]
  ·linarith only [ii,vn,eu,an,cn,hh,cc,xx,gl,we,up,p]
  ·linarith only [ii,iv,eu,an,so,cn,dl,hh,cc,xx,gl,we,p]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·have s2:e≤0 ∨ 1≤e:=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,an,so,cn,dl,hh,cc,xx,gl,we,p,s1,s2]
    ·have s3:r≤89 ∨ 91≤r:=by omega
     rcases s3 with s3|s3
     ·linarith only [vn,eu,an,so,cn,dl,hh,cc,xx,gl,we,p,s3]
     ·linarith only [ii,eu,an,so,cn,dl,hh,xx,fee,we,p,s1,s3]
   ·have vt:=av (by omega)
    linarith only [ii,iv,eu,so,cn,dl,hh,cc,xx,gl,we,p,vt]
  ·linarith only [vn,iv,eu,an,fl,dl,hh,cc,xx,fee,we,up,p]

private theorem local_h64 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 true i v k r w e g a h d c x)
    (hh:h=64) (cc:0≤c) (xx:0≤x) :
    0 ≤ rate73h.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73h,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p|⟨p,px⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,cc,xx,gz,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,cn,cc,xx,gz,nv,p,tr1]
  ·linarith only [ii,iv,cn,dl,hh,cc,xx,gz,kw,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,xx,gz,wi,nv,p]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,an,fl,dl,re,hh,cc,gz,wi,ni,p,px,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,an,fl,dl,hh,cc,gz,nv,p,px,tr1,tr2]
 ·simp only [Rate73.val,rate73h,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  linarith only [ii,iv,eu,cn,dl,hh,cc,xx,gl,ge]
 ·simp only [Rate73.val,rate73h,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  have small:g=4*h → 6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h):=by intro he;simpa [he] using extra
  have big:8*h≤g → g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i:=by intro he;simpa [show g≠4*h by omega] using extra
  have ex:g=4*h ∧ (6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h)) ∨ 8*h≤g ∧ (g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i):=by by_cases he:g=4*h;exact .inl ⟨he,small he⟩;exact .inr ⟨by omega,big (by omega)⟩
  rcases ex with ⟨gm,p|⟨pm,p|p⟩⟩|⟨gm,p|⟨p,px⟩|p⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,hh,xx,fee,gm,p,s1]
   ·have vt:=vl (by omega)
    linarith only [ii,iv,eu,cn,hh,xx,fee,gm,p,vt]
  ·linarith only [ii,iv,eu,an,so,cn,hh,cc,xx,gl,ke,pm,p]
  ·linarith only [ii,iv,eu,cn,hh,cc,xx,gl,bd,p]
  ·rcases size with sm|⟨sm,tw⟩|sm
   ·linarith only [hh,gm,sm]
   ·linarith only [ii,iv,cn,re,hh,xx,gm,p,tw]
   ·linarith only [ii,iv,cn,re,hh,xx,fee,p,sm]
  ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,gm,px]
  ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,gm,p]
 ·simp only [Rate73.val,rate73h,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  have ex:8*h≤g ∨ 0≤d ∨ k-r+w≤h ∨ k-r+w=5*h ∨ 9*h≤k-r+w:=by by_cases he:g=4*h;exact .inr (extra he);left;omega
  rcases ex with p|p|p|p|p
  ·linarith only [ii,vn,eu,an,cn,dl,hh,xx,fee,we,up,p]
  ·linarith only [ii,vn,eu,an,cn,hh,cc,xx,gl,we,up,p]
  ·linarith only [ii,iv,eu,an,so,cn,dl,hh,cc,xx,gl,we,p]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·have s2:e≤0 ∨ 1≤e:=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,an,so,cn,dl,hh,cc,xx,gl,we,p,s1,s2]
    ·have s3:r≤179 ∨ 181≤r:=by omega
     rcases s3 with s3|s3
     ·have s4:i≤0 ∨ 1≤ i:=by omega
      rcases s4 with s4|s4
      ·linarith only [vn,an,so,hh,gl,we,p,s3,s4]
      ·linarith only [eu,an,so,cn,dl,hh,cc,xx,gl,we,p,s1,s4]
     ·linarith only [ii,eu,an,so,cn,dl,hh,xx,fee,we,p,s1,s3]
   ·have vt:=av (by omega)
    have s3:e≤0 ∨ 1≤e:=by omega
    rcases s3 with s3|s3
    ·linarith only [ve,s1,s3]
    ·have s4:r≤179 ∨ 181≤r:=by omega
     rcases s4 with s4|s4
     ·linarith only [iv,so,hh,gl,we,p,s1,vt,s4]
     ·rcases size with sm|⟨sm,tw⟩|sm
      ·linarith only [ii,iv,eu,cn,dl,hh,xx,fee,s4,sm]
      ·linarith only [ii,iv,eu,so,cn,dl,hh,xx,we,p,vt,sm,tw]
      ·linarith only [ii,iv,eu,so,cn,dl,hh,xx,fee,we,p,vt,sm]
  ·linarith only [ii,vn,eu,an,fl,dl,hh,cc,xx,fee,we,up,p]

private theorem local_h128 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 true i v k r w e g a h d c x)
    (hh:h=128) (cc:0≤c) (xx:0≤x) :
    0 ≤ rate73h.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73h,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p|⟨p,px⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,cc,xx,gz,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,cn,cc,xx,gz,nv,p,tr1]
  ·linarith only [ii,iv,cn,dl,hh,cc,xx,gz,kw,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,xx,gz,wi,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,gz,wi,nv,p,px]
 ·simp only [Rate73.val,rate73h,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  linarith only [ii,iv,eu,cn,dl,hh,cc,xx,gl,ge]
 ·simp only [Rate73.val,rate73h,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  have small:g=4*h → 6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h):=by intro he;simpa [he] using extra
  have big:8*h≤g → g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i:=by intro he;simpa [show g≠4*h by omega] using extra
  have ex:g=4*h ∧ (6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h)) ∨ 8*h≤g ∧ (g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i):=by by_cases he:g=4*h;exact .inl ⟨he,small he⟩;exact .inr ⟨by omega,big (by omega)⟩
  rcases ex with ⟨gm,p|⟨pm,p|p⟩⟩|⟨gm,p|⟨p,px⟩|p⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,hh,xx,fee,gm,p,s1]
   ·have vt:=vl (by omega)
    linarith only [ii,iv,eu,cn,hh,xx,fee,gm,p,vt]
  ·linarith only [ii,iv,eu,an,so,cn,hh,cc,xx,gl,ke,pm,p]
  ·linarith only [ii,iv,eu,cn,hh,cc,xx,gl,bd,p]
  ·rcases size with sm|⟨sm,tw⟩|sm
   ·linarith only [hh,gm,sm]
   ·linarith only [ii,iv,cn,re,hh,xx,gm,p,tw]
   ·linarith only [ii,iv,cn,re,hh,xx,fee,p,sm]
  ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,gm,px]
  ·linarith only [ii,iv,eu,cn,hh,xx,fee,bd,gm,p]
 ·simp only [Rate73.val,rate73h,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  have ex:8*h≤g ∨ 0≤d ∨ k-r+w≤h ∨ k-r+w=5*h ∨ 9*h≤k-r+w:=by by_cases he:g=4*h;exact .inr (extra he);left;omega
  rcases ex with p|p|p|p|p
  ·linarith only [ii,vn,eu,an,cn,dl,hh,xx,fee,we,up,p]
  ·linarith only [ii,vn,eu,an,cn,hh,cc,xx,gl,we,up,p]
  ·linarith only [ii,iv,eu,an,so,cn,dl,hh,cc,xx,gl,we,p]
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·have s2:e≤0 ∨ 1≤e:=by omega
    rcases s2 with s2|s2
    ·linarith only [ii,an,so,cn,dl,hh,cc,xx,gl,we,p,s1,s2]
    ·have s3:r≤357 ∨ 359≤r:=by omega
     rcases s3 with s3|s3
     ·linarith only [vn,iv,an,so,hh,gl,we,p,s3]
     ·linarith only [ii,eu,an,so,cn,dl,hh,xx,fee,we,p,s1,s3]
   ·have vt:=av (by omega)
    linarith only [ii,iv,eu,so,cn,dl,hh,cc,xx,gl,we,p,vt]
  ·linarith only [ii,vn,eu,an,fl,dl,hh,cc,xx,fee,we,up,p]

private theorem local_h256 {i v k r w e g a h d cash c x:ℤ}
    (common:Common73 i v k r w e a h d cash)
    (site:Site73 true i v k r w e g a h d c x)
    (hh:256≤h) (cc:0≤c) (xx:0≤x) :
    0 ≤ rate73h.val k r w e g i v d cash c x := by
 obtain ⟨ii,vn,iv,en,eu,rn,er,an,ki,so,cn,fl,dl⟩:=common
 have re:e≤r:=by omega
 simp only [Site73, Bool.false_eq_true, false_and, true_and, if_false, if_true] at site
 rcases site with ⟨gz,node,wi,kw,tr,alt⟩ | ⟨gp,ve,size,far|near|main⟩
 ·simp only [Rate73.val,rate73h,gz,if_neg (show ¬(0:ℤ)<0 by decide)]
  have ni:i+e≤1:=by by_cases hi:i=1 <;> [have:=node (.inl hi);skip] <;> omega
  have nv:v+e≤1:=by by_cases hv:v=1 <;> [have:=node (.inr hv);skip] <;> omega
  rcases alt with p|p|p|⟨p,px⟩
  ·have s1:v≤0 ∨ 1≤v:=by omega
   rcases s1 with s1|s1
   ·linarith only [ii,cn,re,cc,xx,gz,p,s1]
   ·obtain ⟨tr1,tr2,tr3⟩:=tr (by omega)
    linarith only [ii,iv,cn,cc,xx,gz,nv,p,tr1]
  ·linarith only [ii,iv,cn,dl,hh,cc,xx,gz,kw,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,xx,gz,wi,nv,p]
  ·linarith only [ii,en,an,fl,dl,re,hh,cc,gz,wi,nv,p,px]
 ·simp only [Rate73.val,rate73h,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ge,wi,alt⟩:=far
  linarith only [ii,iv,eu,cn,dl,hh,cc,xx,gl,ge]
 ·simp only [Rate73.val,rate73h,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨ke,bd,dn,vl,extra⟩:=near
  have small:g=4*h → 6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h):=by intro he;simpa [he] using extra
  have big:8*h≤g → g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i:=by intro he;simpa [show g≠4*h by omega] using extra
  have ex:g=4*h ∧ (6*h≤d ∨ 2*h≤d ∧ (a+2*g-w-r≤3*h ∨ 2*g-r-i≤6*h)) ∨ 8*h≤g ∧ (g≤d ∨ g=d+h ∧ h≤r+i ∨ 2*h≤r+i):=by by_cases he:g=4*h;exact .inl ⟨he,small he⟩;exact .inr ⟨by omega,big (by omega)⟩
  rcases size with sm|⟨sm,tw⟩|sm
  ·rcases ex with ⟨gm,p|⟨pm,p|p⟩⟩|⟨gm,p|⟨p,px⟩|p⟩
   ·linarith only [ii,iv,cn,re,hh,xx,fee,sm,p]
   ·linarith only [ii,iv,eu,an,so,cn,hh,cc,xx,gl,ke,pm,p]
   ·linarith only [ii,iv,eu,cn,hh,cc,xx,gl,bd,p]
   ·linarith only [hh,sm,gm]
   ·linarith only [hh,sm,gm]
   ·linarith only [hh,sm,gm]
  ·linarith only [ii,iv,eu,cn,re,hh,xx,bd,sm,tw]
  ·linarith only [ii,iv,eu,cn,re,hh,xx,fee,bd,sm]
 ·simp only [Rate73.val,rate73h,if_pos gp]
  obtain ⟨size,fee⟩:=size
  have gl:4*h≤g:=by omega
  obtain ⟨we,up,cap,av,extra⟩:=main
  have ex:8*h≤g ∨ 0≤d ∨ k-r+w≤h ∨ k-r+w=5*h ∨ 9*h≤k-r+w:=by by_cases he:g=4*h;exact .inr (extra he);left;omega
  rcases size with sm|⟨sm,tw⟩|sm
  ·rcases ex with p|p|p|p|p
   ·linarith only [hh,sm,p]
   ·linarith only [ii,vn,eu,an,cn,hh,cc,xx,gl,we,up,p]
   ·linarith only [ii,iv,eu,an,so,cn,dl,hh,cc,xx,gl,we,p]
   ·linarith only [ii,iv,eu,an,so,cn,dl,hh,cc,xx,gl,we,p]
   ·linarith only [ii,vn,eu,an,fl,dl,hh,cc,xx,fee,we,up,p]
  ·linarith only [ii,vn,eu,an,cn,dl,hh,xx,we,up,sm,tw]
  ·linarith only [ii,vn,eu,an,cn,dl,hh,xx,fee,we,up,sm]

private theorem frame73 {j l:ℕ} {i b v k r e w g a z u n D cash c x:ℤ}
    (edge:Bool) (he:edge=true → l+2=j) (hl:edge=false → l+3≤j)
    (ft:Frame j l i b v k r e w g a z u n D)
    (node:g=0 → (i=1 ∨ v=1) → e=0)
    (bonus:l+2=j → EdgeBonus70 ((2:ℤ)^l) g z u n D c x)
    (cn:0≤cash) (floor:8*k-4*w-34-31*i+a+e≤cash) :
    let h:ℤ:=2^l
    Common73 i v k r w e a h (h*D) cash ∧ Site73 edge i v k r w e g a h (h*D) c x := by
 let h:ℤ:=2^l
 have hn:0≤h:=by unfold h;positivity
 have hj:l+2≤j:=by cases edge with
  | true => have:=he rfl;omega
  | false => have:=hl rfl;omega
 have step (p:ℕ) (lp:l+p≤j) : (2:ℤ)^p*h ∣ (2:ℤ)^j := by
  rw[mul_comm,← pow_add];exact pow_dvd_pow _ lp
 have gd:4*h∣g:=(step 2 hj).trans ft.gd
 have zd:4*h∣z:=(step 2 hj).trans ft.zd
 have gl:edge=false → 8*h∣g:=fun t => (step 3 (hl t)).trans ft.gd
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,_,_,ord,lo,cs⟩:=ft
 change h*u=z+k-r+w at ord
 refine ⟨⟨ii,vn,iv,en,eu,rn,er,an,by omega,by omega,cn,floor,?_⟩,?_⟩
 ·have :=mul_le_mul_of_nonneg_left (show -1≤D by omega) hn
  change -h≤h*D
  omega
 simp only [cond_true] at cs
 change Site73 edge i v k r w e g a h (h*D) c x
 rcases cs with ⟨gz,wi,ww,vh,_⟩|⟨gp,z0,ve,ways⟩
 ·refine Or.inl ⟨gz,node gz,wi,by by_cases hw:w<0 <;> [have:=ww hw; skip] <;> omega,?_,?_⟩
  ·intro hv
   obtain ⟨vr,vw,vt⟩:=vh hv
   by_cases hw:w<0
   ·have:=vt hw;omega
   omega
  by_cases dn:0≤D
  ·exact .inl (mul_nonneg hn dn)
  obtain ⟨m,hm⟩:=zd
  have eq:k-r+w=h*(u-4*m):=by linear_combination -ord-hm
  right
  rw[eq]
  by_cases neg:u-4*m≤ -1
  ·have:=mul_le_mul_of_nonneg_left neg hn;left;omega
  right
  have pos:1≤u-4*m:=by omega
  split
  next ed =>
   by_cases big:3≤u-4*m
   ·have:=mul_le_mul_of_nonneg_left big hn;left;omega
   have one:u-4*m=1:=by omega
   rw[one,mul_one]
   refine .inr ⟨rfl,?_⟩
   have pay:=bonus (he ed)
   by_cases zz:z=0
   ·have mn:m=0:=by
     rw[zz] at hm
     exact (mul_eq_zero.mp hm.symm).resolve_left (by unfold h;positivity)
    exact pay.simple gz (by omega)
   exact (Int.le_of_dvd (show 0<z by omega) (show 4*h∣z from ⟨m,hm⟩)).trans pay.cov
  ·have:=mul_le_mul_of_nonneg_left pos hn;omega
 have gp':0<g:=by omega
 have vle:v≤e:=by by_cases hv:v=1 <;> [have:=ve hv; skip] <;> omega
 refine Or.inr ⟨gp',vle,?_,?_⟩
 ·split
  next ed =>
   have pay:=bonus (he ed)
   refine ⟨?_,pay.fee⟩
   by_cases small:g=4*h
   ·exact .inl small
   by_cases mid:g=8*h
   ·exact .inr (.inl ⟨mid,pay.dbl mid⟩)
   have :=Int.le_of_dvd gp' gd
   have :=Int.le_of_dvd (show 0<g-4*h by omega) (dvd_sub gd (dvd_refl _))
   have :=Int.le_of_dvd (show 0<g-8*h by omega) (dvd_sub gd (show 4*h∣8*h from ⟨2,by ring⟩))
   omega
  next ed =>
   have gd8:=gl (by cases edge <;> simp_all)
   have :=Int.le_of_dvd gp' gd8
   by_cases small:g=8*h
   ·exact .inl small
   have :=Int.le_of_dvd (show 0<g-8*h by omega) (dvd_sub gd8 (dvd_refl _))
   omega
 rcases ways with ⟨ge,ge2,_,_,wi⟩|⟨ke,be,vl,un,np,mn⟩|⟨eq,up,cap,av⟩
 ·exact .inl ⟨ge,wi,by clear * - ge2;omega⟩
 ·change g-h*D≤r+i at be
  refine .inr (.inl ⟨ke,by omega,mul_nonneg hn (by omega),?_,?_⟩)
  ·intro hv;have:=vl hv;have:=ve hv;omega
  split
  next ed =>
   obtain ⟨lb,rise⟩:=(bonus (he ed.1)).near ed.2 un np
   by_cases big:4≤n
   ·have:=mul_le_mul_of_nonneg_left (rise big) hn;omega
   have:=mul_le_mul_of_nonneg_left (show n≤3 by omega) hn
   have:=mul_le_mul_of_nonneg_left lb hn
   change a+2*g-w-r≤h*n ∨ 2*g-r-i≤2*(h*n) at mn
   omega
  ·by_cases ok:g≤h*D
   ·exact .inl ok
   have dv:h∣g-h*D:=dvd_sub (dvd_trans (dvd_mul_left _ 4) gd) (dvd_mul_right _ _)
   have :=Int.le_of_dvd (show 0<g-h*D by omega) dv
   by_cases mid:g=h*D+h
   ·omega
   have :=Int.le_of_dvd (show 0<g-h*D-h by omega) (dvd_sub dv (dvd_refl _))
   omega
 refine .inr (.inr ⟨eq,up,cap,av,?_⟩)
 have tu:k-r+w=h*u:=by omega
 rw[tu]
 by_cases dn:0≤D
 ·have :=mul_nonneg hn dn
  split <;> simp [this]
 split
 next ed =>
  intro small
  by_cases low:u≤1
  ·have:=mul_le_mul_of_nonneg_left low hn;omega
  have odd:=(bonus (he ed)).odd small (by omega)
  by_cases mid:u=5
  ·rw[mid];omega
  have:=mul_le_mul_of_nonneg_left (show 9≤u by omega) hn;omega
 ·by_cases low:u≤9
  ·have:=mul_le_mul_of_nonneg_left low hn;omega
  have:=mul_le_mul_of_nonneg_left (show 11≤u by omega) hn;omega

theorem Eligible73.bounds {q:Rate73} {j l:ℕ} (ok:Eligible73 q j l) :
  2≤l ∧ l+2≤j ∧ 0≤q.L ∧ 0≤q.R+q.W ∧ 0≤q.P ∧ 0≤q.C ∧ 0≤q.extra ∧ (l+2≠j → q.C=0 ∧ q.extra=0) := by
 rcases ok with ⟨le,⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩⟩ | ⟨le,⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl|rfl⟩|⟨a,rfl⟩⟩ <;>
  simp [rate73a,rate73b,rate73c,rate73d,rate73e,rate73f,rate73g,rate73h] <;> omega

theorem local73 {q : Rate73} {j l : ℕ} (ok : Eligible73 q j l)
    {i b v k r e w g a z u n D cash c x : ℤ}
    (ft : Frame j l i b v k r e w g a z u n D)
    (node : g=0 → (i=1 ∨ v=1) → e=0)
    (bonus : l+2=j → EdgeBonus70 ((2:ℤ)^l) g z u n D c x)
    (cn : 0≤cash) (floor : 8*k-4*w-34-31*i+a+e≤cash) :
    0 ≤ q.val k r w e g i v ((2:ℤ)^l*D) cash c x := by
 have size (m:ℕ) (p:m≤l) : (2:ℤ)^m≤2^l:=pow_le_pow_right₀ (by decide : (1:ℤ)≤2) p
 rcases ok with ⟨lj,rates⟩|⟨lj,rates⟩
 ·obtain ⟨cm,st⟩:=frame73 false (by simp) (fun _=>lj) ft node bonus cn floor
  rcases rates with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨lo,rfl⟩
  ·apply local_a4 cm st (by decide) (dvd_mul_right _ _)
   ·have zd:4∣z:=(pow_dvd_pow (2:ℤ) (show 2≤j by omega)).trans ft.zd
    have eq:k-r+w=(2:ℤ)^2*u-z:=by have:=ft.ord;omega
    rw[eq];exact dvd_sub (dvd_mul_right _ _) zd
   ·exact (pow_dvd_pow (2:ℤ) lj).trans ft.gd
  ·exact local_b8 cm st (by decide)
  ·exact local_c16 cm st (size 4 lo)
 obtain ⟨cm,st⟩:=frame73 true (fun _=>lj) (by simp) ft node bonus cn floor
 have cc:=(bonus lj).cn
 have xx:=ft.zn.trans (bonus lj).cov
 rcases rates with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨lo,rfl⟩
 ·exact local_d8 cm st (by decide) cc xx
 ·exact local_e16 cm st (by decide) cc xx
 ·exact local_f32 cm st (by decide) cc xx
 ·exact local_g32 cm st (by decide) cc xx
 by_cases a:l=6
 ·subst l;exact local_h64 cm st (by decide) cc xx
 by_cases b:l=7
 ·subst l;exact local_h128 cm st (by decide) cc xx
 exact local_h256 cm st (size 8 (by omega)) cc xx

theorem point73 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {j l:ℕ} (q:Rate73) (ok:Eligible73 q j l) {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:TMove51 db dp dt kind s)
  {cash c x:ℤ} (cn:0≤cash) (ticket:Ticket53 kind s db dp cash)
  (bonus:l+2=j → EdgeBonus70 ((2:ℤ)^l) s.secondNumerator s.secondDenominator u n D c x) (ft:Frame j l kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (node:s.secondNumerator=0 → (kind.lowAllowance=1 ∨ kind.threeCredit=1) → s.finalSource=0)
  (sharp:s.secondNumerator=0 → 2*s.terminalDenominator+s.finalSource=1 →
    s.secondNumerator-s.firstDirection=1 → s.determinantRoot≤1)
  (near:0<s.secondNumerator → s.crossPolynomial<s.secondNumerator →
    0<s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource) →
    u=0 ∧ n-n%2≤D ∧ min (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)) s.logSecond≤(2:ℤ)^l*n) :
  q.due db dp ≤ q.val s.determinantRoot (2*s.terminalDenominator+s.finalSource)
    (s.secondNumerator-s.firstDirection) s.finalSource s.secondNumerator
    kind.lowAllowance kind.threeCredit ((2:ℤ)^l*D) cash c x := by
 obtain ⟨hl,lj,hd,hp,hcash,hc,hx,h0⟩:=ok.bounds
 have credit:0≤q.C*c+q.extra*x:=by
  by_cases ej:l+2=j
  ·exact add_nonneg (mul_nonneg hc (bonus ej).cn) (mul_nonneg hx (ft.zn.trans (bonus ej).cov))
  rw[(h0 ej).1,(h0 ej).2];simp
 have ord:=ft.ord
 rcases mv with ⟨rfl,rfl,_⟩|⟨rfl,_,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·simpa only [Rate73.due,mul_zero,add_zero] using local73 ok ft node bonus cn (Ticket53.free pr ticket).floor
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have h2:(2:ℤ)*2^l∣2^j:=by
   rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
  obtain ⟨z,hz⟩:=h2.trans ft.zd
  have hu:u=2*z:=by
   apply mul_left_cancel₀ (show (2:ℤ)^l≠0 by positivity)
   rw[ord,hz]
   linear_combination k-r+w
  have hd0:=ft.lo
  have hD:0≤D:=by omega
  have plus:=mul_nonneg hd (mul_nonneg (show (0:ℤ)≤2^l by positivity) hD)
  unfold Rate73.due Rate73.val
  rw[raw.low,raw.three]
  have no:=raw.noG
  rw[if_neg (by omega : ¬ 0<s.secondNumerator)]
  linear_combination plus+credit+mul_nonneg hcash cn-q.K*k-q.R*r-q.W*w-q.E*e-q.G*no
 have ss:=raw.normalize pr
 have cop:0<s.secondNumerator → s.secondDenominator=0:=by
  intro h
  exact pr.coprime_second.resolve_left (by omega)
 have so:=raw.so pr 0 (by cases kind <;>decide) (by simp)
 have cc:0≤kind.lowAllowance:=by cases kind <;>decide
 have fs:=shifted_frame70 (j:=j) (l:=l) (by omega) (by omega) (b:=0) (u:=u) (n:=n) ss ⟨le_rfl,cc⟩
   (by clear * - so raw; have :=raw.three; omega) ft.gd ft.zd
   pr.second_numerator_nonneg pr.second_denominator_nonneg cop pr.first_denominator_nonneg
   (by clear * - ord;omega) ft.lo
 obtain ⟨fr,ns,sh⟩:=fs (by
   intro gp cg lf
   have hn:=near gp cg (by clear * - lf;omega)
   unfold TerminalPointNumbers.logSecond at hn
   clear * - hn
   omega)
 have h:=local73 ok fr ns bonus cn (Ticket53.fixed pr raw ticket).floor
 have extra:=mul_nonneg hp (show 0≤dt-dt%2 by have := raw.pos;omega)
 rw[raw.three]
 unfold Rate73.val at h ⊢
 unfold Rate73.due
 linear_combination h+extra
end ProximityPrize.SubmissionBinaryLower.T60
