import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.DdA3
import ProximityPrize.SubmissionLower.DdZqZuDUb
set_option Elab.async false

-- merged module DdZQtCuFa
section Merged_DdZQtCuFa
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Fin.sum_univ_succ→c9,Finset.sum_le_sum→nI,Int.toNat_of_nonneg→lz,Module.finrank→mD,Nat.add_sub_cancel→nq,P5_8_1.blockFlags→lV,P5_8_1.flagSpace→lJ,P5_8_2.factorFlags→lI,P5_8_2.initialFlags→cy,ju.total→aU,mul_left_cancel₀→nX
section
set_option autoImplicit true
namespace P5_8_1

def pathCode (q u:ℕ) :ℕ :=
  if u=61-q∧14≤q∧q≤41 then
    if q≤22 then 0x1300+8*(25-q)+5
    else if q=23 then 0x1513
    else if q≤38 then 0x13
    else if q≤40 then 0x1613
    else 0x131e
  else match q with
  | 42=>if u=19 then 0x16131e else if u=20 then 0x16 else 0
  | 43=>if u=18 then 0x161326 else if u=19 then 0x16 else 0
  | 44=>if u=17 then 0x161326 else if u=18 then 0x1e else 0
  | 45=>if u=16 then 0x16132e else if u=17 then 0x161e else if u=18 then 0x16 else 0
  | 46=>if u=15 then 0x131e2e else if u=16 then 0x1626 else if u=17 then 0x16 else 0
  | 47=>if u=14 then 0x131e36 else if u=15 then 0x1626 else if u=16 then 0x1e else 0
  | 48=>if u=14 then 0x162e else if u=15 then 0x161e else if u=16 then 0x16 else 0
  | 49=>if u=13 then 0x1e2e else if u=14 then 0x1626 else if u=15 then 0x16 else 0
  | 50=>if u=13 then 0x1626 else if u=14 then 0x1e else 0
  | 51=>if u=12 then 0x162e else if u=13 then 0x161e else if u=14 then 0x16 else 0
  | 52=>if u=12 then 0x1626 else if u=13 then 0x16 else 0
  | 53=>if u=11 then 0x1626 else if u=12 then 0x1e else 0
  | 54=>if u=11 then 0x161e else if u=12 then 0x16 else 0
  | 55=>if u=10 then 0x1626 else if u=11 then 0x16 else 0
  | 56=>if u=10 then 0x1e else 0
  | 57=>if u=9 then 0x161e else if u=10 then 0x16 else 0
  | 58=>if u=9 then 0x16 else 0
  | 59=>if u=8 then 0x91e else 0
  | 60=>if u=8 then 0x16 else 0
  | 61=>if u=7 then 0x14090916 else 0
  | 62=>if u=7 then 0x9 else 0
  | 63=>if u=6 then 0x9161411 else 0
  | 64=>if u=6 then 0x140909 else 0
  | 65=>if u=5 then 0x1409091411 else if u=6 then 0x9 else 0
  | 66=>if u=5 then 0x91411 else 0
  | 67=>if u=4 then 0x914111411 else if u=5 then 0x140909 else 0
  | 68=>if u=4 then 0x1409091411 else if u=5 then 0x9 else 0
  | 69=>if u=3 then 0x14090914111411 else if u=4 then 0x91411 else 0
  | 70=>if u=3 then 0x914111411 else if u=4 then 0x140909 else 0
  | 71=>if u=2 then 0x14090914111c19 else if u=3 then 0x1409091411 else if u=4 then 0x9 else 0
  | 72=>if u=2 then 0x14090914111411 else if u=3 then 0x91411 else 0
  | 73=>if u=1 then 0x9141114111c19 else if u=2 then 0x914111411 else if u=3 then 0x140909 else 0
  | 74=>if u=1 then 0x14090914111c19 else if u=2 then 0x1409091411 else if u=3 then 0x9 else 0
  | 75=>if u=0 then 0x14090914111412111c19 else if u=1 then 0x14090914111411 else if u=2 then 0x91411 else 0
  | 76=>if u=0 then 0x914111412111c19 else if u=1 then 0x914111411 else if u=2 then 0x140909 else 0
  | 77=>if u=0 then 0x1409091412111c19 else if u=1 then 0x1409091411 else if u=2 then 0x9 else 0
  | 78=>if u=0 then 0x91411141219 else if u=1 then 0x140911 else if u=2 then 0x9 else 0
  | 79=>if u=0 then 0x140909141219 else if u=1 then 0x11 else if u=2 then 0x9 else 0
  | 80=>if u=0 then 0x14091219 else if u=1 then 0x11 else if u=2 then 0x9 else 0
  | 81=>if u=0 then 0x1219 else if u=1 then 0x11 else if u=2 then 0x9 else 0
  | 82=>if u=0 then 0x1219 else if u=1 then 0x11 else if u=2 then 0x9 else 0
  | 83=>if u=0 then 0x1219 else if u=1 then 0x11 else if u=2 then 0x9 else 0
  | _=>0
def decode :ℕ→ℕ→Steps
  | 0,_=>[]
  | n+1,z=>if z=0 then [] else
    (⟨(z%8-1)%6,Nat.mod_lt _ (by decide)⟩,(z%256)/8) :: decode n (z/256)
def ng (q u:ℕ) :ℕ :=
  let z :=pathCode q u
  min (rows q u) (cols q u - if z=0 then 0 else
    flagLower (iO q) (lV q u) (decode 10 z))
def cV (q:ℕ) :ℕ:=aU (ng q) (86-q)
private def c5W (q:ℕ) :ℕ:=aU (fun u =>
 let z :=pathCode q u
 min (c5X q u) (cols q u - if z=0 then 0 else
  flagLower (iO q) (lV q u) (decode 10 z))) (86-q)
private theorem yY (q:ℕ) :cV q=c5W q:= by
 unfold cV c5W
 congr 1
 funext u
 simp only [ng,eQo]
private theorem step {q r x y :ℕ} (hs :aU cV q=r)
  (hx :c5W q=x) (hy :r + x=y) :aU cV (q+1)=y := by
 rw [aU,hs,yY,hx,hy]
set_option quotPrecheck false in
local notation "az" prev "," value=>step prev (x :=value) (by decide +kernel) (by decide +kernel)
private theorem r0:aU cV 0=0:=rfl
private theorem r1 :aU cV 1=61 :=az r0,61
private theorem r2 :aU cV 2=241 :=az r1,180
private theorem r3:aU cV 3=595:=az r2,354
private theorem r4 :aU cV 4=1175:=az r3,580
private theorem r5:aU cV 5=2030:=az r4,855
private theorem r6:aU cV 6=3206:=az r5,1176
private theorem r7:aU cV 7=4746:=az r6,1540
private theorem r8:aU cV 8=6690:=az r7,1944
private theorem r9:aU cV 9=9075:=az r8,2385
private theorem dz :aU cV 10=11935:=az r9,2860
private theorem dD:aU cV 11=15301 :=az dz,3366
private theorem dK:aU cV 12=19201 :=az dD,3900
private theorem e8:aU cV 13=23611 :=az dK,4410
private theorem gD:aU cV 14=28507:=az e8,4896
private theorem gx :aU cV 15=33865:=az gD,5358
private theorem iu:aU cV 16=39615:=az gx,5750
private theorem kD:aU cV 17=45690:=az iu,6075
private theorem lH :aU cV 18=52026:=az kD,6336
private theorem kR:aU cV 19=58562 :=az lH,6536
private theorem jV:aU cV 20=65240:=az kR,6678
private theorem lp:aU cV 21=72005:=az jV,6765
private theorem kZ:aU cV 22=78805:=az lp,6800
private theorem lQ:aU cV 23=85591 :=az kZ,6786
private theorem nJ:aU cV 24=92317:=az lQ,6726
private theorem nP:aU cV 25=98940:=az nJ,6623
private theorem qA:aU cV 26=105420:=az nP,6480
private theorem tj:aU cV 27=111720:=az qA,6300
private theorem qH :aU cV 28=117840:=az tj,6120
private theorem oQ:aU cV 29=123780:=az qH,5940
private theorem xM:aU cV 30=129540:=az oQ,5760
private theorem xd:aU cV 31=135120:=az xM,5580
private theorem r32 :aU cV 32=140520:=az xd,5400
private theorem A4 :aU cV 33=145740:=az r32,5220
private theorem BY:aU cV 34=150780:=az A4,5040
private theorem Cp:aU cV 35=155640:=az BY,4860
private theorem EZ:aU cV 36=160320:=az Cp,4680
private theorem Iz :aU cV 37=164820:=az EZ,4500
private theorem IB:aU cV 38=169141 :=az Iz,4321
private theorem Ku:aU cV 39=173284 :=az IB,4143
private theorem Hz :aU cV 40=177250:=az Ku,3966
private theorem ID :aU cV 41=181041 :=az Hz,3791
private theorem LU:aU cV 42=184659:=az ID,3618
private theorem Vr :aU cV 43=188106:=az LU,3447
private theorem Xv :aU cV 44=191385:=az Vr,3279
private theorem Xw:aU cV 45=194499:=az Xv,3114
private theorem Cw:aU cV 46=197451 :=az Xw,2952
private theorem Cx :aU cV 47=200245:=az Cw,2794
private theorem zB:aU cV 48=202885:=az Cx,2640
private theorem CR:aU cV 49=205375:=az zB,2490
private theorem Db:aU cV 50=207719:=az CR,2344
private theorem LB:aU cV 51=209922 :=az Db,2203
private theorem De :aU cV 52=211987:=az LB,2065
private theorem LD:aU cV 53=213920:=az De,1933
private theorem OD:aU cV 54=215724 :=az LD,1804
private theorem OK :aU cV 55=217405:=az OD,1681
private theorem LH :aU cV 56=218966:=az OK,1561
private theorem Vb:aU cV 57=220413:=az LH,1447
private theorem Vc:aU cV 58=221749:=az Vb,1336
private theorem WV:aU cV 59=222980:=az Vc,1231
private theorem OL:aU cV 60=224109:=az WV,1129
private theorem OM:aU cV 61=225142 :=az OL,1033
private theorem OP:aU cV 62=226082 :=az OM,940
private theorem Vd:aU cV 63=226935:=az OP,853
private theorem r64 :aU cV 64=227704 :=az Vd,769
private theorem WZ:aU cV 65=228395:=az r64,691
private theorem r66:aU cV 66=229011 :=az WZ,616
private theorem r67:aU cV 67=229558:=az r66,547
private theorem r68:aU cV 68=230039:=az r67,481
private theorem r69:aU cV 69=230460:=az r68,421
private theorem r70:aU cV 70=230824 :=az r69,364
private theorem W7:aU cV 71=231137:=az r70,313
private theorem Vo:aU cV 72=231402 :=az W7,265
private theorem r73:aU cV 73=231625:=az Vo,223
private theorem r74 :aU cV 74=231809:=az r73,184
private theorem r75:aU cV 75=231959:=az r74,150
private theorem r76:aU cV 76=232079:=az r75,120
private theorem r77:aU cV 77=232173:=az r76,94
private theorem r78:aU cV 78=232245:=az r77,72
private theorem r79:aU cV 79=232296:=az r78,51
private theorem Xe :aU cV 80=232332 :=az r79,36
private theorem r81 :aU cV 81=232353:=az Xe,21
private theorem r82 :aU cV 82=232365:=az r81,12
private theorem r83:aU cV 83=232369:=az r82,4
theorem budget:aU cV 84=232369:=az r83,0
end P5_8_1
end
section
set_option autoImplicit true
namespace P5_8_1
open i4
open scoped BigOperators
def c1 :Prop :=
  ∀ q u:ℕ,q<84→u<86-q →
    (Bs q u).rank+Module.finrank F (lJ (iO q) (lV q u))≤ cols q u
def c2 :Prop :=
 ∀ (d:ℕ) (f :Flags),rawLower d f≤ mD F (lJ d f)
def c3:Prop :=
  ∀ (d:ℕ) (f :Flags) (i:Fin 6) (k :ℕ),k*yE i≤d →
    mD F (lJ (d-k*yE i) (remove f i k)) ≤
      mD F (lJ d f)
private theorem cY5 (hc:c2) (hm:c3) (xs :Steps) (d:ℕ) (f :Flags) :
   flagLower d f xs≤ mD F (lJ d f) := by
 induction xs generalizing d f with
 | nil=>exact hc d f
 | cons a xs ih =>
   rcases a with ⟨i,k⟩
   rw [flagLower]
   split
   · rename_i hk
     exact max_le (hc d f) ((ih _ _).trans (hm d f i k hk))
   · exact hc d f
private theorem cap (hp:c1) (hc:c2) (hm:c3) (q u:ℕ) (hq:q<84) (hu:u<86-q) :
   (Bs q u).rank≤ng q u:= by
 unfold ng
 apply le_min
 · exact (fTg q u).trans (min_le_left _ _)
 · split
   · rw [Nat.sub_zero]
     exact (fTg q u).trans (min_le_right _ _)
   · have h:=hp q u hq hu
     have hl:=cY5 hc hm (decode 10 (pathCode q u)) (iO q) (lV q u)
     omega
theorem of_children (h1 :c1) (h2 :c2) (h3:c3) :P5_8.c1 := by
 refine ⟨?_,bsK⟩
 change (∑ q∈Finset.range 84,∑ u∈Finset.range (86-q),
  (GU source q ((u:ℤ)-25)).rank)≤232369
 rw [← budget,ju.abt]
 apply nI
 intro q hq
 rw [cV,ju.abt]
 apply nI
 intro u hu
 exact (cDg q u).trans (cap h1 h2 h3 q u (Finset.mem_range.mp hq) (Finset.mem_range.mp hu))
end P5_8_1
end
section
set_option autoImplicit true
namespace qxVnKgd
open P5_8_2 Finset
private theorem tri_twice (n:ℕ) :tri n*2=n*(n+1) := by
 have h:tri n = ∑ i∈range (n+1),i:= by
  rw [sum_range_id,tri,nq,mul_comm]
 rw [h,sum_range_id_mul_two,nq,mul_comm]
theorem twice_T {x :ℤ} (hx :0≤x) :T x*2=x*(x+1) := by
 have h:=congrArg (fun n:ℕ=>(n:ℤ)) (tri_twice x.toNat)
 push_cast at h
 rwa [lz hx] at h
theorem H_nonpos {w:ℤ} (hw:w≤0) :H w=0:= by
 have h₁: ((w+1)/2).toNat=0:= by omega
 have h₂: (w/2).toNat=0:= by omega
 simp [H,T,h₁,h₂,tri]
private theorem col_half (v w:ℤ) (hv :v≤0) : (yC (v,w) :ℤ)=H w:= by
 by_cases hw:0≤w
 · have hu:max 0 (max v ((w+1)/2))=(w+1)/2 := by omega
   have hr :max ((w+1)/2) w-(w+1)/2=w/2 := by omega
   change (↑(tri (max 0 (max v ((w+1)/2))).toNat +
    tri (max (max 0 (max v ((w+1)/2))) w - max 0 (max v ((w+1)/2))).toNat) :ℤ)=H w
   rw [hu,hr]
   simp [H,T]
 · have hu:max 0 (max v ((w+1)/2))=0:= by omega
   have hw' : max 0 w=0:= by omega
   rw [H_nonpos (by omega :w≤0)]
   change (↑(tri (max 0 (max v ((w+1)/2))).toNat +
    tri (max (max 0 (max v ((w+1)/2))) w - max 0 (max v ((w+1)/2))).toNat) :ℤ)=0
   simp [hu,hw',tri]
private theorem col_square (r :ℤ) : (yC (r,2*r-1) :ℤ)=(max 0 r)^2 := by
 have hu:max 0 (max r ((2*r-1+1)/2))=max 0 r := by omega
 change (↑(tri (max 0 (max r ((2*r-1+1)/2))).toNat +
   tri (max (max 0 (max r ((2*r-1+1)/2))) (2*r-1) -
     max 0 (max r ((2*r-1+1)/2))).toNat) :ℤ)= _
 rw [hu]
 by_cases h:1≤ r
 · rw [max_eq_right (by omega :0≤ r)]
   have h' : max r (2*r-1)-r=r-1 := by omega
   rw [h',Nat.cast_add]
   change T r+T (r-1)= _
   have h₁:=twice_T (by omega :0≤ r)
   have h₂:=twice_T (by omega :0≤ r-1)
   apply nX  (by decide : (2:ℤ)≠0)
   linear_combination h₁+h₂
 · have hr :max 0 r=0:= by omega
   have hr' : max 0 (2*r-1)=0:= by omega
   simp [hr,hr',tri]
private theorem exp_le (d:ℕ) (flags :Flags) :
   T ((d:ℤ)+1)-(yC (flags 0)+(yC (flags 1) :ℤ)+yC (flags 2))
     ≤ (expected d flags :ℤ) := by
 simp only [T,expected]
 have ht: ((d:ℤ)+1).toNat=d+1 := by omega
 rw [ht]
 omega
theorem low_le {q u:ℕ} {e :ℤ} (hq:q<1959)
   (hp:P u≤0) (he :0≤e) (heq :e≤q) :
   low q ((q:ℤ)-e) (O q u-2*e)≤(m5 q u (line e.toNat) :ℤ) := by
 have hd:deg q=q:=min_eq_left hq.le
 have hc:cost (line e.toNat)=e.toNat := by
   simp [cost,line,yE,c9]
 have hcost:cost (line e.toNat)≤deg q:= by rw [hd,hc]; omega
 unfold m5
 rw [ite_eq_left hcost]
 have h:=exp_le (deg q - cost (line e.toNat)) (wD (cy q u) (line e.toNat))
 have h0:wD (cy q u) (line e.toNat) 0=(0,P u) := by
   simp [wD,cy ,P,offset,line,lI,c9]
 have h1 :wD (cy q u) (line e.toNat) 1 =
     ((q:ℤ)-979,2*((q:ℤ)-979)-1) := by
   simp [wD,cy ,line,lI,c9,hd]
   omega
 have h2 :wD (cy q u) (line e.toNat) 2=(-e,O q u-2*e) := by
   simp [wD,cy ,O,offset,line,lI,c9,lz he]
   ring
 have he' : (↑(deg q - cost (line e.toNat)) :ℤ)=q-e := by rw [hd,hc]; omega
 rw [he',h0,h1,h2,col_half 0 _ (le_refl _),H_nonpos hp,col_square,
   col_half _ _ (by omega : -e≤0),zero_add] at h
 simpa only [low,sub_sub] using h
theorem high_le {q u:ℕ} {a c:ℤ} (hq:1959≤q)
   (ha :0≤a) (hc:0≤ c) (hn:a+c≤979) :
   high (P u) (O q u) a c≤(m5 q u (pair a.toNat c.toNat) :ℤ) := by
 have hd:deg q=1959:=min_eq_right hq
 have hcost' : cost (pair a.toNat c.toNat)=a.toNat+a.toNat+c.toNat*2 := by
   simp [cost,pair,yE,c9]
   omega
 have hcost:cost (pair a.toNat c.toNat)≤deg q:= by rw [hd,hcost']; omega
 unfold m5
 rw [ite_eq_left hcost]
 have h:=exp_le (deg q - cost (pair a.toNat c.toNat))
   (wD (cy q u) (pair a.toNat c.toNat))
 have h0:wD (cy q u) (pair a.toNat c.toNat) 0 =
     (-a-c,P u-2*a-c) := by
   simp [wD,cy ,P,offset,pair,lI,c9,
     lz ha,lz hc]
   constructor <;> ring
 have h1 :wD (cy q u) (pair a.toNat c.toNat) 1 =
     (980-a-c,2*(980-a-c)-1) := by
   simp [wD,cy ,pair,lI,c9,hd,
     lz ha,lz hc]
   constructor <;> ring
 have h2 :wD (cy q u) (pair a.toNat c.toNat) 2 =
     (-a-c,O q u-a-2*c) := by
   simp [wD,cy ,O,offset,pair,lI,c9,
     lz ha,lz hc]
   constructor <;> ring
 let n:ℤ:=980-a-c
 have hn' : 1≤n:= by dsimp [n]; omega
 have hd' : (↑(deg q - cost (pair a.toNat c.toNat)) :ℤ)+1=2*n:= by
   rw [hd,hcost']; dsimp [n]; omega
 have ht:T (2*n)=n*(2*n+1) := by
   have h' := twice_T (by omega :0≤2*n)
   apply nX (by decide : (2:ℤ)≠0)
   linear_combination h'
 rw [hd',ht,h0,h1,h2,col_square,col_half _ _ (by omega : -a-c≤0),
   col_half _ _ (by omega : -a-c≤0)] at h
 change n*(n+1) - H (P u-2*a-c) - H (O q u-a-2*c)≤_
 rw [max_eq_right (by omega :0≤n)] at h
 convert h using 1
 ring
theorem high_swap (p o a c:ℤ) :high p o a c=high o p c a := by
 unfold high
 rw [show o-2*c-a=o-a-2*c by ring,show p-c-2*a=p-2*a-c by ring]
 ring
theorem high_both {s p:ℤ} (hs :s≤2939) :
  high p (s-p) (2*p+(s-p)-3919) (2*(s-p)+p-3919)=(2939-s)*(2940-s) := by
 let k :ℤ:=2939-s
 unfold high
 have h1 :p-2*(2*p+(s-p)-3919)-(2*(s-p)+p-3919)=4*k+1 := by dsimp [k]; ring
 have h2 :s-p-(2*p+(s-p)-3919)-2*(2*(s-p)+p-3919)=4*k+1 := by dsimp [k]; ring
 rw [h1,h2]
 have hH :H (4*k+1)=(2*k+1)^2 := by
  unfold H
  rw [show (4*k+1+1)/2=2*k+1 by omega,show (4*k+1)/2=2*k by omega]
  have hl:=twice_T (by dsimp [k]; omega :0≤2*k+1)
  have hr :=twice_T (by dsimp [k]; omega :0≤2*k)
  apply nX (by decide : (2:ℤ)≠0)
  linear_combination hl+hr
 rw [hH]
 dsimp [k]
 ring
end qxVnKgd
end

end Merged_DdZQtCuFa

-- merged module DdZkuTDfa
section Merged_DdZkuTDfa
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming DFunLike.congr_fun → zmU, Fin.last → zym, Fin.sum_univ_three → zCj, Fin.val → zf5, Finsupp.degree_eq_sum → zFi, Ideal.Quotient.mk → zVv, Ideal.Quotient.mk_surjective → zld, Ideal.span → zye, Module.finrank → zsE, MvPolynomial → z3y, MvPolynomial.X → z9v, MvPolynomial.algHom_ext → zpH
section
namespace P5_8_5
noncomputable section
open i4 P5_8 MvPolynomial
open scoped BigOperators
theorem linear_eval {σ:Type*} [Finite σ] (I:Ideal (z3y σ nU))
  (hI: (affineHilbertPolynomial I).natDegree=1) (x :ℚ) :
  (affineHilbertPolynomial I).eval x =
    affineDegree I*x+(affineHilbertPolynomial I).coeff 0:= by
 have h:=Polynomial.eq_X_add_C_of_natDegree_le_one hI.le
 have hd:affineDegree I=(affineHilbertPolynomial I).coeff 1 := by
  simp [affineDegree,Polynomial.leadingCoeff,hI]
 nth_rw 1 [h]
 simp [hd]
theorem linear_degree_integral {σ:Type*} [Finite σ] (I:Ideal (z3y σ nU))
  (hI: (affineHilbertPolynomial I).natDegree=1) :
  ∃ z :ℤ,affineDegree I=(z :ℚ) := by
 obtain ⟨m,hm⟩:=exists_eval_affineHilbertPolynomial I
 have h₀:=hm m le_rfl
 have h₁:=hm (m+1) (Nat.le_succ m)
 rw [linear_eval I hI] at h₀ h₁
 refine ⟨(affineHilbertFunction I (m+1) :ℤ)-affineHilbertFunction I m,?_⟩
 push_cast at h₁ ⊢
 linarith
private theorem ab6 (L R:BL 2) :
  ke L R=zye {L} ⊔ zye {R} := by
 simp only [ke,← Ideal.span_union,Set.singleton_union]
private theorem cancel_cut {L R x :BL 2} (h:IsRelPrime L R)
  (hx :R*x∈zye {L}) :x∈zye {L} :=
 Ideal.mem_span_singleton.mpr (h.dvd_of_dvd_mul_left (Ideal.mem_span_singleton.mp hx))
theorem dOy {L R:BL 2} (hL:L≠0)
   (hrel :IsRelPrime L R) {P:Ideal (BL 2)}
   (hP:P∈(ke L R).minimalPrimes) :
   (affineHilbertPolynomial P).natDegree=1 := by
 rw [ab6] at hP
 let:P.IsPrime :=hP.isPrime
 obtain ⟨J,hJ,hJP⟩:=Ideal.exists_minimalPrimes_le (le_sup_left.trans hP.le)
 have hnot:R∉J:= by
   intro hr
   obtain ⟨y,hy,hRy⟩:=Ideal.exists_mul_mem_of_mem_minimalPrimes hJ hr
   exact hy (cancel_cut hrel hRy)
 have hcut:P∈(J ⊔ zye {R}).minimalPrimes :=
   ⟨⟨hP.isPrime,sup_le hJP (le_sup_right.trans hP.le)⟩,
     fun Q hQ hQP=>hP.2 ⟨hQ.1,(sup_le_sup_right hJ.le _).trans hQ.2⟩ hQP⟩
 let:J.IsPrime :=hJ.isPrime
 have htop:=natDegree_affineHilbertPolynomial_add_one_of_mem_minimalPrimes_span_singleton hL hJ
 rw [Nat.card_fin] at htop
 have hlow:=principalCut_natDegree_affineHilbertPolynomial_add_one hnot hcut
 omega
private theorem bDL {L R:BL 2} (hrel :IsRelPrime L R) :
  IsLeftRegular (zVv (zye {L}) R) := by
 intro x y h
 obtain ⟨x,rfl⟩:=zld x
 obtain ⟨y,rfl⟩:=zld y
 change zVv (zye {L}) R* zVv _ x =
  zVv (zye {L}) R* zVv _ y at h
 rw [← map_mul,← map_mul,Ideal.Quotient.eq,← mul_sub] at h
 exact Ideal.Quotient.eq.mpr (cancel_cut hrel h)
theorem component_count {L R:BL 2} (hL:L≠0)
    (hrel :IsRelPrime L R) (F:ProperCharts L R) :
    F.count≤L.totalDegree*R.totalDegree := by
  classical
  by_cases he :F.count=0
  · simp [he]
  let I:Ideal (BL 2) :=zye {L}
  have hI:I ≠ ⊤ := by
    have hF:=F.minimal ⟨0,Nat.pos_of_ne_zero he⟩
    rw [ab6] at hF
    intro ht
    exact hF.isPrime.ne_top (top_le_iff.mp (ht ▸ le_sup_left.trans hF.le))
  have hd:=natDegree_affineHilbertPolynomial_span_singleton_add_one hL hI
  rw [Nat.card_fin] at hd
  change (affineHilbertPolynomial I).natDegree+1=3 at hd
  have hdI: (affineHilbertPolynomial I).natDegree=2 := by omega
  have hpure (P:Ideal (BL 2)) (hP:P∈(ke L R).minimalPrimesFinset) :
      (affineHilbertPolynomial P).natDegree=1 :=
    dOy hL hrel (Ideal.mem_minimalPrimesFinset.mp hP)
  have hsum:=principalCut_sum_factorial_mul_leadingCoeff_minimalPrimes_le (bDL hrel)
    (le_rfl :R.totalDegree≤R.totalDegree) (fun P hP=> by
      change _=(affineHilbertPolynomial I).natDegree - 1
      rw [hpure P (by rwa [ab6]),hdI])
  rw [← ab6,mul_assoc] at hsum
  change _≤(R.totalDegree :ℚ)*affineDegree I at hsum
  rw [affineDegree_span_singleton hL,mul_comm] at hsum
  have hs : (∑ P∈(ke L R).minimalPrimesFinset,affineDegree P) ≤
      (L.totalDegree :ℚ)*R.totalDegree := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun P hP => ?_) hsum
    rw [affineDegree,hpure P hP,hdI]
  have hunit (i:Fin F.count) : (1 :ℚ)≤affineDegree (F.component i) := by
    obtain ⟨z,hz⟩:=linear_degree_integral _ (dOy hL hrel (F.minimal i))
    have hpos :=affineDegree_pos (F.minimal i).isPrime.ne_top
    rw [hz] at hpos ⊢
    exact_mod_cast (Int.add_one_le_of_lt (show 0<z by exact_mod_cast hpos))
  have hb: (F.count:ℚ)≤(L.totalDegree :ℚ)*R.totalDegree := by
    calc
      _ = ∑ _:Fin F.count,(1 :ℚ) := by simp
      _ ≤ ∑ i,affineDegree (F.component i) :=Finset.sum_le_sum fun i _=>hunit i
      _ = ∑ P∈Finset.univ.image F.component,affineDegree P :=
        (Finset.sum_image F.distinct.injOn).symm
      _ ≤ ∑ P∈(ke L R).minimalPrimesFinset,affineDegree P :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro P hP
          obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hP
          exact Ideal.mem_minimalPrimesFinset.mpr (F.minimal i)) (fun P _ _=>affineDegree_nonneg P)
      _≤_:=hs
  exact_mod_cast hb
end
end P5_8_5
end
section
namespace P5_8_5
noncomputable section
open i4 P5_8 MvPolynomial
section
variable (P:Ideal (BL 2)) (T:Chart 2)
abbrev VF :=
 Localization.Away (zVv P T.denominator)
def localize :BL 2 →ₐ[nU] VF P T :=
  (IsScalarTower.toAlgHom nU (BL 2 ⧸ P) (VF P T)).comp
    (Ideal.Quotient.mkₐ nU P)
def aOc:VF P T :=
 IsLocalization.Away.invSelf (zVv P T.denominator)
theorem cKm :
  localize P T T.denominator*aOc P T=1 :=
 IsLocalization.Away.mul_invSelf (zVv P T.denominator)
def qR:jo →ₐ[nU] VF P T :=
 aeval fun i=>localize P T (T.numerator i)*aOc P T
variable {P T}
private def Bt {y :Fin 3→nU} (hy :y∈chartOpen P T) :
  (BL 2 ⧸ P) →ₐ[nU] nU :=
 Ideal.Quotient.liftₐ P (aeval y) fun q hq=>hy.1 q hq
private def amk {y :Fin 3→nU} (hy :y∈chartOpen P T) :
  VF P T →ₐ[nU] nU :=
 IsLocalization.Away.liftAlgHom (f :=Bt hy)
  (zVv P T.denominator) (isUnit_iff_ne_zero.mpr hy.2)
private theorem aII {y :Fin 3→nU} (hy :y∈chartOpen P T)
  (q:BL 2) :amk hy (localize P T q)=eval y q :=
 IsLocalization.Away.lift_eq (g:=(Bt hy).toRingHom)
  (zVv P T.denominator) (isUnit_iff_ne_zero.mpr hy.2)
  (zVv P q)
private theorem bfV {y :Fin 3→nU} (hy :y∈chartOpen P T)
  (q:jo) :amk hy (qR P T q)=eval (T.output y) q:= by
 have hu:=congrArg (amk hy) (cKm P T)
 rw [map_mul,aII,map_one] at hu
 have hi:amk hy (aOc P T)=(eval y T.denominator)⁻¹:= by
  rw [← one_div]
  exact (eq_div_iff hy.2).mpr ((mul_comm _ _).trans hu)
 have h: (amk hy).comp (qR P T)=aeval (T.output y) := by
  apply zpH
  intro i
  change amk hy (qR P T (z9v i))=aeval (T.output y) (z9v i)
  rw [qR,aeval_X,map_mul,aII,hi,aeval_X,Chart.output,div_eq_mul_inv]
 exact zmU h q
private theorem cMz [P.IsPrime]
    (hD:T.denominator∉P) {z :VF P T}
    (hz : ∀ y (hy :y∈chartOpen P T),amk hy z=0) :z=0:= by
  obtain ⟨m,a,ha⟩:=IsLocalization.Away.surj
    (zVv P T.denominator) z
  obtain ⟨q,rfl⟩:=zld a
  change z*localize P T T.denominator^m=localize P T q at ha
  have hq:q∈P:= by
    have hmul :T.denominator*q∈P:= by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K:=nU) P]
      intro y hy
      change eval y (T.denominator*q)=0
      by_cases hyD:eval y T.denominator=0
      · rw [map_mul,hyD,zero_mul]
      · have hy' : y∈chartOpen P T:=⟨hy,hyD⟩
        have he :=congrArg (amk hy') ha
        rw [map_mul,map_pow,aII,aII,hz y hy',zero_mul] at he
        rw [map_mul,← he,mul_zero]
    exact (‹P.IsPrime›.mem_or_mem hmul).resolve_left hD
  have hq0:localize P T q=0:= by
    change algebraMap (BL 2 ⧸ P) (VF P T)
      (zVv P q)=0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq,map_zero]
  rw [hq0] at ha
  exact ((IsLocalization.Away.algebraMap_isUnit (S:=VF P T)
    (zVv P T.denominator)).pow m).mul_right_cancel
      (ha.trans (zero_mul _).symm)
theorem bHO [P.IsPrime]
   (hD:T.denominator∉P) :vanishingIdeal nU (T.output '' chartOpen P T)=RingHom.ker (qR P T).toRingHom:= by
 ext q
 change q∈vanishingIdeal nU (T.output '' chartOpen P T)↔qR P T q=0
 constructor
 · intro hq
   apply cMz hD
   intro y hy
   rw [bfV hy]
   exact hq _ ⟨y,hy,rfl⟩
 · intro hq
   rintro _ ⟨y,hy,rfl⟩
   change eval (T.output y) q=0
   rw [← bfV hy,hq,map_zero]
private def KT (j:ℕ) :jo :=
 ∑ i:Fin k,C ((i.val.choose j:nU)*center^(i.val-j))*z9v i
private theorem d2w (y :Fin k→nU) (j:ℕ) :
  eval y (KT j)=awb y j:= by
 simp [KT,awb]
private theorem dH7
  (hT : ∀ y∈chartOpen P T,∀ j:Fin 3,awb (T.output y) j.val=y j) [P.IsPrime]
  (hD:T.denominator∉P) :
  (qR P T).comp (aeval fun j:Fin 3=>KT j.val)=localize P T:= by
 apply zpH
 intro j
 change qR P T (aeval (fun j:Fin 3=>KT j.val) (z9v j)) =
  localize P T (z9v j)
 rw [aeval_X,← sub_eq_zero]
 apply cMz hD
 intro y hy
 rw [map_sub,bfV,aII,d2w,eval_X,hT y hy j,sub_self]
theorem enK {L R:BL 2} (F:ProperCharts L R) (i:Fin F.count) :
    (F.ideal i).IsPrime ∧
      (affineHilbertPolynomial (F.ideal i)).natDegree =
        (affineHilbertPolynomial (F.component i)).natDegree := by
  let P:=F.component i
  let T:=F.bY i
  let:P.IsPrime :=(F.minimal i).isPrime
  have hD:T.denominator∉P:=F.den_reg i
  have hne :zVv P T.denominator≠0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hD
  let:IsDomain (VF P T) :=Localization.Away.isDomain hne
  have hreg:=(IsRegular.of_ne_zero hne).1
  change (vanishingIdeal nU (T.output '' chartOpen P T)).IsPrime ∧
    (affineHilbertPolynomial (vanishingIdeal nU (T.output '' chartOpen P T))).natDegree =
      (affineHilbertPolynomial P).natDegree
  rw [bHO hD]
  refine ⟨RingHom.ker_isPrime _,le_antisymm ?_ ?_⟩
  · let E :=awayPresentationEquiv P T.denominator
    exact (natDegree_affineHilbertPolynomial_le_of_injective
      (E.symm.toAlgHom.comp (Ideal.kerLiftAlg (qR P T)))
      (E.symm.injective.comp (Ideal.kerLiftAlg_injective (qR P T)))).trans
      (natDegree_affineHilbertPolynomial_awayPresentationIdeal_le P T.denominator)
  · exact natDegree_affineHilbertPolynomial_le_of_away_range P T.denominator hreg
      (qR P T)
      (fun q=>⟨_,zmU (dH7 (F.recover i) hD) q⟩) le_rfl
end
end
end P5_8_5
end
section
namespace P5_8_5
noncomputable section
open i4 aFz P5_8 MvPolynomial
private def Admissible (a :Jn) :Prop :=
 a.C≤a.B∧2*a.C≤a.J∧a.J≤a.B+a.C
def within (a b:Jn) :Prop :=a.B≤b.B∧a.J≤b.J∧a.C≤b.C
theorem A9 :
  0<chartCaps.C∧2*chartCaps.C<chartCaps.J∧chartCaps.J<chartCaps.B:= by
 have hB:small.B=84:=rfl
 have hJ:small.J=26:=rfl
 have hC:small.C=11 :=rfl
 simp only [chartCaps,a₀,D,e,hB,hJ,hC]
 decide
theorem bct :Admissible chartCaps := by
 obtain ⟨_,hCJ,hJB⟩:=A9
 refine ⟨?_,hCJ.le,?_⟩ <;> omega
theorem repair_ok (a :Jn) :Admissible a.repair := by
 rcases a with ⟨B,J,C⟩
 simp only [Admissible,Jn.repair]
 omega
theorem jetCaps_ok (p:BL 2) :Admissible (jetCaps p) := by
 have hindex (v :Fin 3 →₀ ℕ) :v.weight zf5=v 1+2*v 2 := by
   simp [Finsupp.weight_eq_sum,zCj,Nat.mul_comm]
 refine ⟨degreeOf_le_totalDegree _ _,?_,?_⟩
 · change 2*p.degreeOf (zym 2)≤p.weightedTotalDegree zf5
   have hd:p.degreeOf (zym 2)≤p.weightedTotalDegree zf5/2 := by
    apply degreeOf_le_iff.mpr
    intro v hv
    have hw:=le_weightedTotalDegree zf5 hv
    rw [hindex] at hw
    change v 2≤p.weightedTotalDegree zf5/2
    omega
   omega
 · change p.weightedTotalDegree zf5≤p.totalDegree+p.degreeOf (zym 2)
   rw [weightedTotalDegree,Finset.sup_le_iff]
   intro v hv
   have ht:=le_totalDegree hv
   have hc:=(degreeOf_le_iff.mp (le_rfl :p.degreeOf (zym 2)≤_)) v hv
   change v.degree≤p.totalDegree at ht
   rw [zFi,zCj] at ht
   rw [hindex]
   change v 2≤p.degreeOf (zym 2) at hc
   omega
def mix (a b u:Jn) :ℚ :=
  a.B*(b.C*((u.J:ℚ) - 2*u.C)+u.C*b.J) +
  a.J*(b.C*((u.B:ℚ) - u.J)+u.C*((b.B:ℚ)+b.C - b.J)) +
  a.C*(((b.B:ℚ) - b.C)*((u.J:ℚ) - 2*u.C) +
    ((b.J:ℚ) - 2*b.C)*((u.B:ℚ) - u.J+u.C))
theorem boxDifference_linear (u a b:Jn) (m:ℚ) :
  boxDifference u a b m=mix a b u*m+boxDifference u a b 0:= by
 unfold boxDifference anJ mix
 ring
theorem mix_symm (a b u:Jn) :mix a b u=mix b a u:= by
 unfold mix
 ring
theorem mix_mono {a a' b u:Jn} (h:within a a') (hb:Admissible b)
  (hu:2*u.C≤u.J) (hu' : u.J≤u.B) :mix a b u≤ mix a' b u:= by
 obtain ⟨hB,hJ,hC⟩:=h
 obtain ⟨hbB,hbJ,hbBJ⟩:=hb
 have p:0≤(u.J:ℚ) - 2*u.C:=sub_nonneg.mpr (by exact_mod_cast hu)
 have q:0≤(u.B:ℚ) - u.J:=sub_nonneg.mpr (by exact_mod_cast hu')
 have r :0≤(b.B:ℚ)+b.C - b.J:=sub_nonneg.mpr (by exact_mod_cast hbBJ)
 have s :0≤(b.B:ℚ) - b.C:=sub_nonneg.mpr (by exact_mod_cast hbB)
 have t:0≤(b.J:ℚ) - 2*b.C:=sub_nonneg.mpr (by exact_mod_cast hbJ)
 unfold mix
 gcongr
private theorem cast_mixedTerm {x y z :Jn} (hy :Admissible y) (hz :Admissible z) :
  (mixedTerm x y z :ℚ)=x.C*((y.J:ℚ) - y.C)*(2*(z.B:ℚ) - z.J) := by
 have hc:y.C≤y.J:= by have :=hy.2.1; omega
 have hj:z.J≤2*z.B:= by obtain ⟨h₁,_,h₂⟩:=hz; omega
 simp [mixedTerm,Nat.cast_sub hc,Nat.cast_sub hj]
theorem floor_mix (a b u:Jn)
  (ha :Admissible a) (hb:Admissible b) (hu:Admissible u) :
  ⌊mix a b u⌋ = (tW a b u:ℤ) := by
 unfold tW
 rw [← Int.ofNat_ediv_ofNat,← Rat.floor_natCast_div_natCast]
 congr 1
 simp only [Nat.cast_add,cast_mixedTerm ha hu,cast_mixedTerm ha hb,
  cast_mixedTerm hb hu,cast_mixedTerm hb ha,cast_mixedTerm hu ha,cast_mixedTerm hu hb]
 norm_num
 unfold mix
 ring
end
end P5_8_5
end
section
set_option autoImplicit true
namespace P5_8_3
noncomputable section
open i4 P5_8 PolynomialDifferential ReedSolomon.HiddenDerivative MvPolynomial


def topWeight:JetVariable 2→ℕ:=Pi.single (some (zym 2)) 1
def nativeBand (s :Jn) :Submodule K Equation :=
 restrictWeightedDegree jetDegreeWeight s.B ⊓
 (restrictWeightedDegree indexWeight s.J ⊓ restrictWeightedDegree topWeight s.C)
def rows (w:Node→K) (T:ℕ) :Submodule K Equation :=
  (nativeBand donorCaps ⊓ restrictWeightedDegree (differentialWeight N) T) ⊓
    ⨅ i:Node,(localConstraintAt (d:=2) bo8.m (node i) (w i)).ker
def symbolBand (s :Jn) :Submodule K (z3y (Fin 3) K) :=
  restrictSupport K
    {u:Fin 3 →₀ ℕ | u.degree≤ s.B∧u.weight zf5≤ s.J∧u (zym 2)≤ s.C}
def powerCaps (a :Jn) (l:ℕ) :Jn:=⟨l*a.B,l*a.J,l*a.C⟩
def dM (a s :Jn) :Prop :=a.B≤ s.B∧a.J≤ s.J∧a.C≤ s.C
instance (a s :Jn) :Decidable (dM a s) := by
 unfold dM
 infer_instance
def layerBound (a :Jn) (l:ℕ) :ℕ :=
  if dM (powerCaps a l) donorCaps then
    zsE K (symbolBand (donorCaps.wD (powerCaps a l)))
  else 0
structure CommonData (Q P:Equation) where
 common :Equation
 divisor :Equation
 left:Equation
 right:Equation
 common_dvd:common∣divisor
 azo:Q=divisor*left
 az7:P=divisor*right
 coprime :IsRelPrime left right
 support : ∃ l:ℕ,apQ.initial divisor∣apQ.initial common^l
 combine : ∀ (R:Equation) (l:ℕ),
   (∀ F:Equation,Irreducible F→F∣Q→F∣P →
     0<jetTotalDegree F→F^l∣R)→ common^l∣R
end
end P5_8_3
end
section
set_option autoImplicit true
namespace P5_8_3
noncomputable section
open i4 P5_8 PolynomialDifferential MvPolynomial Finset
open scoped BigOperators
set_option maxHeartbeats 400000
abbrev jetCaps (P:BL 2) :Jn :=
 ⟨P.totalDegree,P.weightedTotalDegree zf5,P.degreeOf (zym 2)⟩
private theorem total_weight :
  (fun j:Option (Fin 3)=>j.elim 0 (1 :Fin 3→ℕ))=jetDegreeWeight:= by
 funext j
 cases j <;> rfl
private theorem top_weight :
  (fun j:Option (Fin 3)=>j.elim 0 (Pi.single (zym 2) (1 :ℕ)))=topWeight:= by
 funext j
 cases j <;> simp [topWeight,Pi.single_apply]
theorem initial_caps (Q:Equation) :jetCaps (apQ.initial Q)=caps Q:= by
 unfold jetCaps caps
 congr 1
 · rw [← weightedTotalDegree_one,apQ.b6k,total_weight]
   rfl
 · exact apQ.b6k zf5 Q
 · rw [← weightedTotalDegree_piSingle,apQ.b6k,top_weight,topWeight,
    weightedTotalDegree_piSingle]
   rfl
private theorem exponent_weights (u:Fin 3 →₀ ℕ) :
   u.degree=u 0+(u 1+u (zym 2)) ∧
    u.weight zf5=u 1+2*u (zym 2) := by
 constructor
 · rw [zFi,Fin.sum_univ_succ,Fin.sum_univ_two]
   rfl
 · rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_succ,Fin.sum_univ_two]
   simp only [Fin.val_zero,Fin.val_succ,Fin.val_one,smul_eq_mul,mul_zero,mul_one,zero_add]
   change u 1+u (Fin.last 2)*2= _
   rw [Nat.mul_comm _ 2]
theorem actual_caps (P:BL 2) :
   (jetCaps P).C≤(jetCaps P).B∧2*(jetCaps P).C≤(jetCaps P).J ∧
     (jetCaps P).J≤(jetCaps P).B+(jetCaps P).C:= by
 classical
 change P.degreeOf (zym 2)≤P.totalDegree ∧
   2*P.degreeOf (zym 2)≤P.weightedTotalDegree zf5 ∧
   P.weightedTotalDegree zf5≤P.totalDegree+P.degreeOf (zym 2)
 refine ⟨degreeOf_le_totalDegree _ _,?_,?_⟩
 · have h:P.degreeOf (zym 2)≤P.weightedTotalDegree zf5/2 := by
     apply degreeOf_le_iff.mpr
     intro u hu
     have hw:=le_weightedTotalDegree zf5 hu
     rw [(exponent_weights u).2] at hw
     omega
   omega
 · apply Finset.sup_le
   intro u hu
   have hb:=le_totalDegree hu
   have hc:=monomial_le_degreeOf (zym 2) hu
   obtain ⟨h1,h2⟩:=exponent_weights u
   change u.degree≤P.totalDegree at hb
   rw [h1] at hb
   rw [h2]
   omega
theorem repair_band {s :Jn} {P:BL 2} (h:dM (jetCaps P) s) :
  P∈aFz.GS s.repair.B s.repair.J s.repair.C:= by
 obtain ⟨hB,hJ,hC⟩:=h
 obtain ⟨hcB,hcJ,hJC⟩:=actual_caps P
 have hc: (jetCaps P).C≤ min s.C (min s.B (s.J/2)) := by
  exact le_min hC (le_min (hcB.trans hB) (by omega))
 exact aFz.aIz.mpr ⟨hB,le_min hJ (hJC.trans (Nat.add_le_add hB hc)),hc⟩
theorem mem_nativeBand {s :Jn} {Q:Equation} : Q∈nativeBand s↔dM (caps Q) s := by
 simp only [nativeBand,Submodule.mem_inf,mem_restrictWeightedDegree_iff_weightedTotalDegree_le,
  topWeight,weightedTotalDegree_piSingle]
 rfl
theorem caps_dvd {G H :Equation} (h:G∣H) (hH :H≠0) :dM (caps G) (caps H) := by
 refine ⟨weightedTotalDegree_le_of_dvd jetDegreeWeight h hH,
  weightedTotalDegree_le_of_dvd indexWeight h hH,?_⟩
 change G.degreeOf (some (zym 2))≤H.degreeOf (some (zym 2))
 simpa only [topWeight,weightedTotalDegree_piSingle] using weightedTotalDegree_le_of_dvd topWeight h hH
theorem c54 {s :Jn} {G H L Q:Equation} (hQ:Q≠0) (hG:G∣H)
   (he :Q=H*L) (h:dM (caps Q) s) :dM (caps L) (s.wD (caps G)) := by
 have hn:H*L≠0:=he ▸ hQ
 have hH :=left_ne_zero_of_mul hn
 have hL:=right_ne_zero_of_mul hn
 have ⟨hGB,hGJ,hGC⟩:=caps_dvd hG hH
 obtain ⟨hB,hJ,hC⟩:=h
 rw [he] at hB hJ hC
 change (H*L).weightedTotalDegree jetDegreeWeight≤ s.B at hB
 change (H*L).weightedTotalDegree indexWeight≤ s.J at hJ
 change (H*L).degreeOf (some (zym 2))≤ s.C at hC
 rw [weightedTotalDegree_mul _ _ _ hH hL] at hB hJ
 rw [degreeOf_mul_eq hH hL] at hC
 refine ⟨?_,?_,?_⟩
 · change H.weightedTotalDegree jetDegreeWeight≥G.weightedTotalDegree jetDegreeWeight at hGB
   change L.weightedTotalDegree jetDegreeWeight≤ s.B-G.weightedTotalDegree jetDegreeWeight
   omega
 · change H.weightedTotalDegree indexWeight≥G.weightedTotalDegree indexWeight at hGJ
   change L.weightedTotalDegree indexWeight≤ s.J-G.weightedTotalDegree indexWeight
   omega
 · change H.degreeOf (some (zym 2))≥G.degreeOf (some (zym 2)) at hGC
   change L.degreeOf (some (zym 2))≤ s.C-G.degreeOf (some (zym 2))
   omega
def layerCost (a :Jn) (l:ℕ) :ℕ :=
 if dM (powerCaps a l) donorCaps then aMt (donorCaps.wD (powerCaps a l)) else 0
private theorem division_fiber (W e i:ℕ) (he :0<e) :
   ((range (W+1)).filter (fun T=>(W - T)/e=i)).card≤e := by
 classical
 suffices hcard: ((range (W+1)).filter (fun T=>(W - T)/e=i)).card≤(range e).card by
   simpa only [card_range] using hcard
 apply card_le_card_of_injOn (fun T=>(W - T) % e)
 · intro T _
   exact mem_range.mpr (Nat.mod_lt _ he)
 · intro T hT U hU h
   obtain ⟨ht,ht'⟩:=mem_filter.mp hT
   obtain ⟨hu,hu'⟩:=mem_filter.mp hU
   have ht0:=mem_range.mp ht
   have hu0:=mem_range.mp hu
   have htd:=Nat.mod_add_div (W - T) e
   have hud:=Nat.mod_add_div (W-U) e
   rw [ht'] at htd
   rw [hu'] at hud
   dsimp only at h
   omega
theorem cofactor_eq (a :Jn) (ha :0<a.B) :
  Gq a = ∑ i∈range (donorCaps.B/a.B),layerCost a (i+1) := by
 unfold Gq
 apply sum_congr rfl
 intro i hi
 have hb:=(Nat.le_div_iff_mul_le ha).mp (Nat.succ_le_of_lt (mem_range.mp hi))
 simp only [layerCost,dM,powerCaps,hb,true_and]
theorem group_cutoffs (W e M:ℕ) (he :0<e) (cost:ℕ→ℕ)
    (hzero : ∀ j,M≤j→ cost j=0) :
    (∑ T∈range (W+1),cost ((W - T)/e))≤e * ∑ i∈range M,cost i:= by
  classical
  have hs (T:ℕ) :cost ((W - T)/e) =
      ∑ i∈range M,if (W - T)/e=i then cost i else 0:= by
    let j:=(W - T)/e
    change cost j = ∑ i∈range M,if j=i then cost i else 0
    by_cases hj:j<M
    · rw [sum_eq_single j]
      · simp
      · intro i _ hi
        exact ite_eq_right (Ne.symm hi)
      · intro hn
        exact (hn (mem_range.mpr hj)).elim
    · rw [hzero j (Nat.le_of_not_gt hj)]
      symm
      apply sum_eq_zero
      intro i hi
      exact ite_eq_right (show ¬ j=i from fun h=>hj (h.symm ▸ mem_range.mp hi))
  calc
    _ = ∑ T∈range (W+1),∑ i∈range M,
        if (W - T)/e=i then cost i else 0:=sum_congr rfl fun T _=>hs T
    _ = ∑ i∈range M,∑ T∈range (W+1),
        if (W - T)/e=i then cost i else 0:=sum_comm
    _ ≤ ∑ i∈range M,e*cost i:= by
      apply sum_le_sum
      intro i _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (division_fiber W e i he)
    _ = _:=(mul_sum ..).symm
end
end P5_8_3
end
section
namespace P5_8_5
noncomputable section
open i4 P5_8 MvPolynomial Filter
open scoped BigOperators
def c1 :Prop :=
  ∀ {L R:BL 2} (F:ProperCharts L R),∃ shift:ℕ,∀ m:ℕ,
    (∑ i,affineHilbertFunction (F.ideal i) m) ≤
      zsE nU (aEl (ke L R) chartCaps (m+shift))
def c2 :Prop :=
  ∀ (L R:BL 2),L≠0→R≠0→ IsRelPrime L R →
    ∀ (u:Jn),0< u.C→2*u.C< u.J→u.J< u.B →
    ∀ᶠ m:ℕ in atTop,
      (zsE nU (aEl (ke L R) u m) :ℚ) ≤
        boxDifference u (jetCaps L) (jetCaps R) m
theorem cp0 {a b c d:ℚ}
   (h : ∀ᶠ m:ℕ in atTop,a*(m:ℚ)+b≤ c*(m:ℚ)+d) :a≤ c:= by
 let line (s t:ℚ) :Polynomial ℚ:=Polynomial.C s*Polynomial.X+Polynomial.C t
 have hd (s t:ℚ) : (line s t).natDegree≤1 :=
   Polynomial.natDegree_add_le_of_degree_le
     ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp)
 have h' : ∀ᶠ m:ℕ in atTop,(line a b).eval (m:ℚ)≤(line c d).eval (m:ℚ) :=
   h.mono fun _ hm=> by simpa [line] using hm
 simpa [line] using Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
   (hd a b) (hd c d) h'
end
end P5_8_5
end

end Merged_DdZkuTDfa

-- merged module DdZeLOjNb
section Merged_DdZeLOjNb
set_option Elab.async false
set_option synthInstance.maxHeartbeats 400000
open _root_ renaming Finsupp.add_apply→mD,Finsupp.single_apply→ oD,Function.Injective→ oK,Ideal.Quotient.mk→lJ,LinearMap.finrank_le_finrank_of_injective→ ov,LinearMap.mulLeft→ oj,Module.finrank→nI,Nat.le_mul_of_pos_right→ oZ,Nat.one_mul→lV,Nat.sub_add_cancel→ oY,Nat.succ_mul→ oq,P5_8.chartCaps→nq,P5_8_1.factorForm→cy,P5_8_1.factorOrders→n5,P5_8_1.flagSpace→aU,P5_8_1.sourceOrders→c9,P5_8_1.targetOrders→lI,P5_8_5.localize→lz,Submodule.finrank_map_le→ oz,Subtype.ext→ ox,Subtype.val→ oy,congrArg→nX
section
set_option autoImplicit true
namespace q2aXx2a
open P5_8_1 MvPolynomial
open scoped Pointwise
local instance :Fact (Nat.Prime i4.p) :=⟨KoalaBear.is_prime⟩
private abbrev Exponent:=Fin 3 →₀ ℕ
private abbrev OnSupport (p:lK) (P:Exponent→Prop) := ∀ e∈p.support,P e
private theorem on_add {p q:lK} {P:Exponent→Prop}
  (hp:OnSupport p P) (hq:OnSupport q P) :OnSupport (p+q) P:= by
 intro e he
 exact (Finset.mem_union.mp (support_add he)).elim (hp e) (hq e)
private theorem on_sub {p q:lK} {P:Exponent→Prop}
  (hp:OnSupport p P) (hq:OnSupport q P) :OnSupport (p - q) P:= by
 intro e he
 exact (Finset.mem_union.mp (support_sub (Fin 3) p q he)).elim (hp e) (hq e)
private theorem on_mul {p q:lK} {P Q R:Exponent→Prop}
  (hp:OnSupport p P) (hq:OnSupport q Q)
  (h : ∀ a b,P a→Q b→R (a+b)) :OnSupport (p*q) R:= by
 classical
 intro e he
 obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp (support_mul p q he)
 exact h a b (hp a ha) (hq b hb)
local notation "Xₚ" => (MvPolynomial.X:Fin 3→lK)
local notation "sₑ" => (fun i:Fin 3=>Finsupp.single i (1 :ℕ))
private theorem on_X {i:Fin 3} {P:Exponent→Prop} (h:P (sₑ i)) :
  OnSupport (Xₚ i) P:= by
 intro e he
 rw [support_X,Finset.mem_singleton] at he
 rwa [he]
private theorem on_XX {i j:Fin 3} {P:Exponent→Prop} (h:P (sₑ i+sₑ j)) :
  OnSupport (Xₚ i*Xₚ j) P:= by
 intro e he
 simp only [MvPolynomial.X,monomial_mul_monomial] at he
 have he' := Finset.mem_singleton.mp (support_monomial_subset he)
 rwa [he']
private theorem mem_space {p:lK} {d:ℕ} {f :Flags} :
 p∈aU d f↔(OnSupport p (fun e=>e.degree=d∧c9 f e)) ∧
   OnSupport (contactChange p) (lI f) :=Iff.rfl
private noncomputable def contactFactor (i:Fin 6) :lK :=
 ![Xₚ 2,Xₚ 1,Xₚ 0 - Xₚ 2,Xₚ 0+Xₚ 1 - Xₚ 2,Xₚ 0,
   Xₚ 0*Xₚ 1+Xₚ 0*Xₚ 2 - Xₚ 2*Xₚ 2] i
private theorem contact_factor (i:Fin 6) :contactChange (cy i)=contactFactor i:= by
 fin_cases i <;> simp [cy ,contactFactor,contactChange] <;> ring
private theorem factor_mem (i:Fin 6) :
    cy i∈aU (yE i) (n5 i) := by
  rw [mem_space]
  constructor
  · fin_cases i <;> simp only [cy ,sub_mul]
    case' «0» => apply on_X
    case' «1» => apply on_X
    case' «2» => refine on_sub (on_X ?_) (on_X ?_)
    case' «3» => apply on_X
    case' «4» => refine on_add (on_sub (on_X ?_) (on_X ?_)) (on_X ?_)
    case' «5» => refine on_add (on_sub (on_XX ?_) (on_XX ?_)) (on_XX ?_)
    all_goals
      simp only [yE,n5 ,c9,map_add,Finsupp.degree_single,
        mD,oD]
      decide
  · rw [contact_factor]
    fin_cases i <;> simp only [contactFactor,Matrix.cons_val_zero',Matrix.cons_val_succ']
    case' «0» => apply on_X
    case' «1» => apply on_X
    case' «2» => refine on_sub (on_X ?_) (on_X ?_)
    case' «3» => refine on_sub (on_add (on_X ?_) (on_X ?_)) (on_X ?_)
    case' «4» => apply on_X
    case' «5» => refine on_sub (on_add (on_XX ?_) (on_XX ?_)) (on_XX ?_)
    all_goals
      simp only [lI,n5 ,mD,oD]
      decide
private theorem b2K (i:Fin 6) :cy i≠0:= by
 let point :Fin 6→Fin 3→F :=
  ![![0,0,1],![0,1,0],![1,0,0],![1,0,0],![1,0,0],![1,0,1]]
 intro h
 have he :=nX (fun p:lK=>eval (point i) p) h
 fin_cases i <;> simp [point,cy] at he
private def scale (k :ℕ) (f :Flags) :Flags :=
 ((k*f.1.1,k*f.1.2),(k*f.2.1.1,k*f.2.1.2),(k*f.2.2.1,k*f.2.2.2))
private theorem mul_mem {p q:lK} {d e :ℕ} {f g h:Flags}
   (hp:p∈aU d f) (hq:q∈aU e g)
   (hs : ∀ a b,c9 f a→c9 g b→c9 h (a+b))
   (ht : ∀ a b,lI f a→lI g b→lI h (a+b)) :
   p*q∈aU (d+e) h:= by
 obtain ⟨hps,hpt⟩:=mem_space.mp hp
 obtain ⟨hqs,hqt⟩:=mem_space.mp hq
 refine mem_space.mpr ⟨on_mul hps hqs ?_,?_⟩
 · rintro a b ⟨ha,hfa⟩ ⟨hb,hgb⟩
   exact ⟨by rw [map_add,ha,hb],hs a b hfa hgb⟩
 · rw [map_mul]
   exact on_mul hpt hqt ht
private theorem factor_pow_mem (i:Fin 6) (k :ℕ) :
   cy i^k∈aU (k*yE i) (scale k (n5 i)) := by
 induction k with
 | zero =>
   rw [pow_zero,mem_space,map_one]
   exact ⟨by simp [OnSupport,c9,scale],by simp [OnSupport,lI,scale]⟩
 | succ k ih =>
   rw [pow_succ,oq]
   refine mul_mem ih (factor_mem i) ?_ ?_
   · intro a b ha hb
     simp only [c9,scale,mD,oq] at *
     omega
   · intro a b ha hb
     simp only [lI,scale,mD,oq] at *
     omega
private theorem restore_mem {p:lK} {d:ℕ} {f :Flags} {i:Fin 6} {k :ℕ}
   (hk :k*yE i≤d)
   (hp:p∈aU (d - k*yE i) (remove f i k)) :
   cy i^k*p∈aU d f := by
 have h:=mul_mem (factor_pow_mem i k) hp (h:=f)
   (by
     intro a b ha hb
     simp only [c9,scale,remove,mD] at *
     omega)
   (by
     intro a b ha hb
     simp only [lI,scale,remove,mD] at *
     omega)
 rwa [Nat.add_sub_of_le hk] at h
private theorem space_finite (d:ℕ) (f :Flags) :Module.Finite F (aU d f) := by
 let S:Set Exponent := {e | e.degree=d∧c9 f e}
 have hS:S.Finite :=
  (Finsupp.finite_of_degree_eq d).subset (fun _ he=>he.1)
 have :Finite S:=hS.to_subtype
 have :Module.Finite F (restrictSupport F S) :=Module.Finite.of_basis (basisRestrictSupport F S)
 have hle :aU d f≤ restrictSupport F S:=inf_le_left
 exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
theorem proof :P5_8_1.c3:= by
 intro d f i k hk
 have :=space_finite d f
 let L:aU (d - k*yE i) (remove f i k) →ₗ[F] aU d f :=
  (oj F (cy i^k)).restrict (fun _ hp=>restore_mem hk hp)
 apply ov (f :=L)
 intro x y hxy
 apply ox
 exact mul_left_cancel₀ (pow_ne_zero _ (b2K i)) (nX oy hxy)
end q2aXx2a
end
section
namespace qIWmIFe
noncomputable section
open i4 P5_8 P5_8_5 MvPolynomial
open aFz (GS aIz bJy)
open scoped BigOperators
private abbrev kA (m:ℕ) :=
 GS (m*chartCaps.B) (m*chartCaps.J) (m*chartCaps.C)
private theorem band_mul {m n:ℕ} {p q:BL 2}
  (hp:p∈kA m) (hq:q∈kA n) :p*q∈kA (m+n) := by
 simpa only [kA,Nat.add_mul] using bJy hp hq
private theorem one_band_zero : (1 :BL 2)∈kA 0:= by
 have hw:weightedTotalDegree Fin.val (1 :BL 2)=0:= by
  rw [← C_1,weightedTotalDegree_C]
 exact aIz.mpr ⟨totalDegree_one.le,hw.le,(degreeOf_one _).le⟩
private theorem chart_rank {L R:BL 2} (F:ProperCharts L R)
   (i:Fin F.count) (m:ℕ) :
   affineHilbertFunction (F.ideal i) m ≤
     nI nU (aEl (F.component i) nq m) := by
 let P:=F.component i
 let T:=F.bY i
 let:P.IsPrime :=(F.minimal i).isPrime
 change affineHilbertFunction (vanishingIdeal nU (T.output '' chartOpen P T)) m≤_
 rw [bHO (F.den_reg i)]
 let j:=IsScalarTower.toAlgHom nU (BL 2 ⧸ P) (VF P T)
 let δ:=lz P T T.denominator
 have hδ:IsUnit δ :=
   IsLocalization.Away.algebraMap_isUnit (S:=VF P T)
     (lJ P T.denominator)
 let y (a :Fin k) :=lz P T (T.numerator a)*aOc P T
 have hy (a :Fin k) :δ*y a=lz P T (T.numerator a) := by
   change lz P T T.denominator*(lz P T (T.numerator a)*aOc P T)= _
   rw [mul_left_comm _ (lz P T (T.numerator a)),cKm,mul_one]
 let V (n:ℕ) :=(aEl P nq n).map j.toLinearMap
 let W (n:ℕ) :=(V n).comap (oj nU (δ^n))
 have hW (n:ℕ) (z :VF P T) :
     z∈W n ↔ ∃ p∈kA n,lz P T p=δ^n*z := by
   change δ^n*z∈V n↔_
   simp only [V,aEl,← Submodule.map_comp,← AlgHom.comp_toLinearMap,
     Submodule.mem_map,AlgHom.toLinearMap_apply,lz ,j]
 have hD:T.denominator∈kA 1 := by
   rw [kA,lV,lV,lV]
   exact aIz.mpr (F.bands i).1
 have hN (a :Fin k) :T.numerator a∈kA 1 := by
   rw [kA,lV,lV,lV]
   exact aIz.mpr ((F.bands i).2 a)
 have hpow (n:ℕ) :T.denominator^n∈kA n:= by
   induction n with
   | zero=>simpa only [pow_zero] using one_band_zero
   | succ n ih=>rw [pow_succ]; exact band_mul ih hD
 have hmono:Monotone W:= by
   intro n l hnl z hz
   obtain ⟨p,hp,he⟩:=(hW _ _).mp hz
   refine (hW _ _).mpr ⟨T.denominator^(l - n)*p,?_,?_⟩
   · simpa only [oY hnl] using band_mul (hpow (l - n)) hp
   · rw [map_mul,map_pow,he,← mul_assoc,← pow_add,oY hnl]
 have hmul (a :Fin k) (n:ℕ) (z :VF P T) (hz :z∈W n) :
     y a*z∈W (n+1) := by
   obtain ⟨p,hp,he⟩:=(hW _ _).mp hz
   refine (hW _ _).mpr ⟨p*T.numerator a,band_mul hp (hN a),?_⟩
   rw [map_mul,he,← hy a,pow_succ]
   ac_rfl
 have h0: (1 :VF P T)∈W 0 :=
   (hW _ _).mpr ⟨1,one_band_zero,by simp⟩
 let Q:=RingHom.ker (qR P T).toRingHom
 let ι: (jo ⧸ Q) →ₐ[nU] VF P T:=Ideal.kerLiftAlg (qR P T)
 have hmem (x :quotientDegreeLE Q m) :δ^m*ι x.val∈V m:= by
   obtain ⟨p,hp,he⟩:=mem_quotientDegreeLE.mp x.property
   change ι x.val∈W m
   rw [← he]
   change aeval y p∈W m
   simpa only [lV] using aeval_mem_of_forall_mul_mem y hmono h0 hmul hp
 let f :quotientDegreeLE Q m →ₗ[nU] V m :=
   (((oj nU (δ^m)).comp ι.toLinearMap).domRestrict
     (quotientDegreeLE Q m)).codRestrict (V m) hmem
 have hf :oK f := by
   intro x z hxz
   have h:δ^m*ι x.val=δ^m*ι z.val :=nX oy hxz
   exact ox (Ideal.kerLiftAlg_injective (qR P T) ((hδ.pow m).mul_left_cancel h))
 exact (ov hf).trans (oz _ _)
private theorem component_ranks {L R:BL 2} (F:ProperCharts L R) :
    ∃ shift:ℕ,∀ m:ℕ,
      (∑ i,nI nU (aEl (F.component i) nq m)) ≤
        nI nU (aEl (ke L R) nq (m+shift)) := by
  classical
  obtain ⟨s,hs⟩:=Ideal.exists_separators_of_pairwise_not_le
    (fun i=>(F.minimal i).isPrime) (fun i j hij =>
      Ideal.not_le_of_mem_minimalPrimes (F.minimal i) (F.minimal j) (fun h=>hij (F.distinct h)))
  let cost (i:Fin F.count) :=
    (s i).totalDegree+(s i).weightedTotalDegree Fin.val+(s i).degreeOf (Fin.last 2)
  let shift := ∑ i,cost i
  obtain ⟨hc,hj,hb⟩:=A9
  have hJ:0<chartCaps.J:= by omega
  have hB:0<chartCaps.B:= by omega
  have hsBand (i:Fin F.count) :s i∈kA shift:= by
    have hcost:cost i≤ shift :=
      Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    change (s i).totalDegree+(s i).weightedTotalDegree Fin.val +
      (s i).degreeOf (Fin.last 2)≤ shift at hcost
    exact aIz.mpr
      ⟨(show (s i).totalDegree≤ shift by omega).trans (Nat.le_mul_of_pos_right _ hB),
       (show (s i).weightedTotalDegree Fin.val≤ shift by omega).trans (oZ  _ hJ),
       (show (s i).degreeOf (Fin.last 2)≤ shift by omega).trans (oZ  _ hc)⟩
  refine ⟨shift,fun m => ?_⟩
  let U (i:Fin F.count) :=aEl (F.component i) nq m
  let V:=aEl (ke L R) nq (m+shift)
  let q:=LinearMap.pi fun i=>(Ideal.Quotient.factorₐ nU (F.minimal i).le).toLinearMap
  let f : ((i:Fin F.count)→U i) →ₗ[nU] ((i:Fin F.count)→BL 2 ⧸ F.component i) :=
    LinearMap.pi fun i =>
      (oj nU (lJ (F.component i) (s i))).comp
        ((U i).subtype.comp (LinearMap.proj i))
  have hf :oK f := by
    intro x y he
    funext i
    let: (F.component i).IsPrime :=(F.minimal i).isPrime
    have hne :lJ (F.component i) (s i)≠0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp (fun h=>(hs i i).mp h rfl)
    exact ox (mul_left_cancel₀ hne (congrFun he i))
  have hmem (x : (i:Fin F.count)→U i) :f x∈V.map q:= by
    have hr (i:Fin F.count) :
        ∃ p∈kA m,lJ (F.component i) p=(x i).val :=
      Submodule.mem_map.mp (x i).property
    choose p hp he using hr
    refine Submodule.mem_map.mpr
      ⟨lJ (ke L R) (∑ j,p j*s j),
       Submodule.mem_map.mpr ⟨_,Submodule.sum_mem _ fun j _=>band_mul (hp j) (hsBand j),rfl⟩,?_⟩
    funext i
    change lJ (F.component i) (∑ j,p j*s j) =
      lJ (F.component i) (s i)*(x i).val
    rw [map_sum,Finset.sum_eq_single i]
    · rw [map_mul,he,mul_comm]
    · intro j _ hji
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((F.component i).mul_mem_left _ ((hs j i).mpr hji))
    · simp
  have (i:Fin F.count) :Module.Free nU (U i) :=Module.Free.of_divisionRing nU _
  change (∑ i,nI nU (U i))≤nI nU V
  rw [← Module.finrank_pi_fintype]
  exact (ov (f :=f.codRestrict _ hmem)
    (fun _ _ he=>hf (nX oy he))).trans (oz q V)
theorem proof :P5_8_5.c1 := by
 intro L R F
 obtain ⟨shift,hs⟩:=component_ranks F
 exact ⟨shift,fun m=>(Finset.sum_le_sum fun i _=>chart_rank F i m).trans (hs m)⟩
end
end qIWmIFe
end

end Merged_DdZeLOjNb
