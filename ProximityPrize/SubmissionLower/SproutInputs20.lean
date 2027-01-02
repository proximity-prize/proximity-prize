import ProximityPrize.SubmissionLower.LinearBigStack19
import ProximityPrize.SubmissionLower.LinearSmallR1q0
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 75000000
set_option maxRecDepth 45000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
namespace mZK
open Finset
theorem m0v(g s u y z B h:ℕ)(hs:s+g≤368)(hu:u≤368)
  (hu3:u≤3*s)(hb:B=889-2*g)
  (hy:y≤u)(hz:z≤u-y)(hh:h=525-(B+y+z)):
  h≤525-u∧525≤2*B+y+h∧525≤3*B+h:=by omega
def fRc(n i d:ℕ)(b c:ℕ→ℕ):=
 let L:=range n
 132167*10*(∑j∈L,idx i d (c j) (b j)) +
  262144*((∑j∈L,plus i d (c j) (b j))-(∑j∈L,minus i d (c j) (b j))) +
  20*(525*178276-14*46109)*(704*n - ∑j∈L,length i d (c j) (b j))
theorem mZX(i d n:ℕ)(b c:ℕ→ℕ)(hd:i+d≤102)
  (hp:∀j,j<n→i+d+c j≤175)(hr:∀j,j<n→2*(i+d)+c j≤204)
  (hw:∀j,j<n→4*i+3*d+2*c j+b j≤368)(hn:0<n)(ht:n≤4096):
  aCF i d n (pack n b) (pack n c)=fRc n i d b c:=by
 let w:=368-4*i-3*d
 let e:=102-i-d
 let f (j:ℕ):=175-i-d-c j
 let r (j:ℕ):=min e (f j)
 let v₀ (j:ℕ):=204-2*i-2*d-c j
 let t (j:ℕ):=min (f j+r j) (min (2*v₀ j) (v₀ j+min e (c j)))
 let s (j:ℕ):=w-2*c j-b j
 let g (j:ℕ):=i+d+c j+b j
 let B (j:ℕ):=889-2*g j
 let l (j:ℕ):=min (703-g j) (B j)+1
 let u (j:ℕ):=
  let x:=min (3*s j) (2*s j+r j)
  let q:=min x (w-2*c j+min (c j) (r j))
  let q:=min q ((6*s j+3*b j)/4)
  let q:=min q ((4*s j+2*b j+r j)/3)
  let q:=min q (s j+t j)
  min q ((2*s j+b j+t j)/2)
 let y (j:ℕ):=min (min (r j) (t j/2)) (u j/3)
 let z (j:ℕ):=min (t j-y j) ((u j-y j)/2)
 let h (j:ℕ):=525-(B j+y j+z j)
 have hs (j:ℕ) (hj:j<n):s j+g j≤368:=by
  have:=hw j hj
  unfold s g w;omega
 have hg (j:ℕ) (hj:j<n):g j≤368:=by have:=hs j hj;omega
 have hu (j:ℕ) (hj:j<n):u j≤368:=by
  have q:u j≤w-2*c j+min (c j) (r j):=
   (min_le_left ..).trans ((min_le_left ..).trans
    ((min_le_left ..).trans ((min_le_left ..).trans (min_le_right ..))))
  apply q.trans
  apply(Nat.add_le_add le_rfl (min_le_left (c j) (r j))).trans
  have:=hw j hj;unfold w;omega
 have hu3 (j:ℕ):u j≤3*s j:=
  (min_le_left ..).trans ((min_le_left ..).trans ((min_le_left ..).trans
   ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..)))))
 have hy (j:ℕ):y j≤u j:=(min_le_right ..).trans (Nat.div_le_self ..)
 have hy' (j:ℕ):y j≤t j:=
  (min_le_left ..).trans ((min_le_right ..).trans (Nat.div_le_self ..))
 have hz (j:ℕ):z j≤u j-y j:=(min_le_right ..).trans (Nat.div_le_self ..)
 have safety (j:ℕ) (hj:j<n):=
  m0v (g j) (s j) (u j) (y j) (z j) (B j) (h j) (hs j hj) (hu j hj)
   (hu3 j) rfl (hy j) (hz j) rfl
 have a:=Fit.one n
 have b':Fit n 368 (pack n b) b:=⟨rfl,fun j hj=>by have:=hw j hj;omega⟩
 have c':Fit n 175 (pack n c) c:=⟨rfl,fun j hj=>by have:=hp j hj;omega⟩
 have len':=(Fit.item n w (show w≤368 by unfold w;omega)).sub (c'.mul 2)
  (fun j hj=>by have:=hw j hj;unfold w;omega)
 have S:=len'.sub b' (fun j hj=>by have:=hw j hj;unfold w;omega)
 have G:=((Fit.item n (i+d) hd).add c').add b'
 have B0:=(Fit.item n 889 le_rfl).sub (G.mul 2) (fun j hj=>by
  change 2*g j≤889;have:=hg _ hj;omega)
 have L:=(((Fit.item n 703 le_rfl).sub G (fun j hj=>by
  change g j≤703;have:=hg _ hj;omega)).low B0).add a
 have E:=Fit.item n e (show e≤102 by unfold e;omega)
 have F:=(Fit.item n (175-i-d) (show 175-i-d≤175 by omega)).sub c'
  (fun j hj=>by have:=hp j hj;omega)
 have V:=(Fit.item n (204-2*i-2*d) (show 204-2*i-2*d≤204 by omega)).sub c'
  (fun j hj=>by have:=hr j hj;omega)
 have R:=E.low F
 have T:=(F.add R).low ((V.mul 2).low (V.add (E.low c')))
 have p:=Fit.item n 525 le_rfl
 have xS:=(S.mul 3).low ((S.mul 2).add R)
 have q₀:=xS.low (len'.add (c'.low R))
 have q₁:=q₀.low (((S.mul 6).add (b'.mul 3)).quarter)
 have q₂:=q₁.low ((((S.mul 4).add (b'.mul 2)).add R).arP)
 have q₃:=q₂.low (S.add T)
 have u':=q₃.low ((((S.mul 2).add b').add T).abu)
 have U:=p.sub u' (fun j hj=>(hu j hj).trans Dp)
 have y':=(R.low T.abu).low u'.arP
 have uY:=u'.sub y' (fun j _=>hy j)
 have z':=(T.sub y' (fun j _=>hy' j)).low uY.abu
 have v:=uY.sub z' (fun j _=>hz j)
 have h':=p.diff ((B0.add y').add z')
 have A₀:=(((B0.mul 2).add y').add h').sub p (fun j hj=>(safety j hj).2.1)
 have A₁:=((B0.mul 3).add h').sub p (fun j hj=>(safety j hj).2.2)
 have A':=A₀.low A₁.abu
 have C:=A₁.sub A' (fun j _=>
  (min_le_right ..).trans (Nat.div_le_self ..))
 have W:=(y'.add z').high ((u'.mul 2).diff ((S.mul 2).add b'))
 have P:=((u'.mul 3).diff ((S.mul 4).add (b'.mul 2))).high
  (((W.add a).abu).high (W.diff E))
 have hi:i≤102:=Nat.le_trans (Nat.le_add_right i d) hd
 have I:=Fit.item n i hi
 have I5:=Fit.item n (5*i) (show 5*i≤510 from Nat.mul_le_mul_left 5 hi)
 have yS:=I.low ((F.diff P).low (B0.diff (U.add v)))
 have k:=(U.add a).diff L
 have gap:=k.diff h'
 have fail:=a.low ((I5.add v).diff U)
 have hI:=h'.diff I
 have h5:=(h'.add a).diff I5
 have k5:=k.diff I5
 have uH:=U.sub h' (fun j hj=>(safety j hj).1)
 have l1:=L.sub a (fun j _=>show 1≤l j from Nat.succ_pos _)
 have lA:=l1.diff A'
 have lC:=l1.diff C
 have HH:=m0u n i hn ht (y'.coe Dp) (z'.coe Dp) (v.coe Dp)
  (uH.coe Dp) h' (L.coe Dp) (lA.coe Dp)
  (lC.coe Dp) (hI.coe Dp) (h5.coe Dp) (k5.coe Dp)
  (k.coe Dp) (yS.coe Dp) (gap.coe Dp) (fail.coe Dp)
  (U.coe Dp) (G.coe Dp)
 refine Eq.trans ?_ (HH.trans ?_)
 · rfl
 · have hmin (x y:ℕ):Nat.min x y=min x y:=rfl
   simp only[w,e,fRc,group,idx,length,plus,minus,gV2,cell,len,hmin,Nat.add_sub_cancel]
end mZK
end
section
namespace mZK
open Finset
def valid(i d c:ℕ):=i+d+c≤175∧2*(i+d)+c≤204∧4*i+3*d+2*c≤368
def fee(i d c b:ℕ):=
 132167*10*idx i d c b+262144*(plus i d c b-minus i d c b) +
 20*(525*178276-14*46109)*(704-length i d c b)
theorem mZY(n:ℕ)(f g:ℕ→ℕ)(h:∀j,j<n→ g j≤f j):
  (∑j∈range n,f j)-(∑j∈range n,g j)= ∑j∈range n,(f j-g j):=by
 have hx:(∑j∈range n,(f j-g j))+(∑j∈range n,g j)= ∑j∈range n,f j:=by
  rw[←sum_add_distrib];exact sum_congr rfl fun j hj=>Nat.sub_add_cancel (h _ (mem_range.mp hj))
 omega
theorem mZZ(n i d:ℕ)(b c:ℕ→ℕ)(hd:i+d≤102)
  (hv:∀j,j<n→valid i d (c j))(hb:∀j,j<n→ b j<len i d (c j)):
  fRc n i d b c= ∑j∈range n,fee i d (c j) (b j):=by
 have hk (j:ℕ) (hj:j<n):minus i d (c j) (b j)≤plus i d (c j) (b j):=by
  obtain⟨ha,ha',hw⟩:=hv j hj
  have:=hb j hj;unfold len at this
  exact(Nat.le_add_left ..).trans (scalar i d _ _ hd ha ha' (by omega))
 have hl:=mZY n (fun _=>704) (fun j=>length i d (c j) (b j)) (by
  intro j _;simp only[length];omega)
 simp only[sum_const,card_range,smul_eq_mul,mul_comm n 704] at hl
 unfold fRc
 dsimp only
 rw[hl,mZY n (fun j=>plus i d (c j) (b j)) (fun j=>minus i d (c j) (b j)) hk]
 simp only[fee,sum_add_distrib,mul_sum]
theorem mZR(i d c:ℕ)(hd:i+d≤102)(hv:valid i d c):
  mZQ i d c= ∑b∈range (len i d c),fee i d c b:=
 mZZ (len i d c) i d (fun j=>j) (fun _=>c) hd (fun _ _=>hv) (fun _ hj=>hj)
theorem mZV(i d p q:ℕ)(hd:i+d≤102)(hv:∀j,j<q→valid i d (p+j))
  (hq:0<q)(h:q*(368-4*i-3*d+1)≤4096):
  mZU i d q p= ∑j∈range q,mZQ i d (p+j):=by
 let w:=368-4*i-3*d
 let zz:=block w p q
 obtain⟨b,c,hb,hc,hlim,hs⟩:=mZ1 w p q
 have H (j:ℕ) (hj:j<zz.n):valid i d (c j):=by
  obtain⟨h1,h2,_⟩:=hlim j hj
  have he:=hv (c j-p) (by omega)
  rwa[Nat.add_sub_of_le h1] at he
 have B (j:ℕ) (hj:j<zz.n):b j<len i d (c j):=(hlim j hj).2.2
 have hw (j:ℕ) (hj:j<zz.n):4*i+3*d+2*c j+b j≤368:=by
  have:=(H j hj).2.2;have h₁:=B j hj;unfold len at h₁;omega
 obtain⟨hn,ht⟩:=mZN w p q hq h
 change aCF i d zz.n (zz.b+Nat.shiftLeft zz.br (32*zz.n)) (zz.c+Nat.shiftLeft zz.cr (32*zz.n))=_
 change mZJ zz.n zz.b zz.br b at hb
 change mZJ zz.n zz.c zz.cr c at hc
 rw[hb.whole,hc.whole,mZX i d _ b c hd
  (fun j hj=>(H j hj).1) (fun j hj=>(H j hj).2.1) hw hn ht,
  mZZ _ _ _ _ _ hd H B,hs (fee i d)]
 exact sum_congr rfl fun j hj=>(mZR i d _ hd (hv _ (mem_range.mp hj))).symm
theorem mZ0(i d c:ℕ)(hd:i+d≤102)(hp:i+d+c≤175)(hr:2*(i+d)+c≤204)
  (hw:4*i+3*d+2*c≤368):upper i d c=mZQ i d c:=by
 have hv (j:ℕ) (hj:j<1):valid i d (c+j):=by
  rw[show j=0 by omega,add_zero]
  exact⟨hp,hr,hw⟩
 simpa only[upper,sum_range_one,Nat.add_zero] using mZV i d c 1 hd hv (by decide) (by omega)
theorem mZW(f:ℕ→ℕ)(n:ℕ):loop f n= ∑j∈range n,f j:=by
 induction n with
 | zero=>simp[loop]
 | succ n ih=>rw[loop,ih,sum_range_succ]
theorem combine(f g:ℕ→ℕ)(m t:ℕ)(ht:0<t)
  (h:∀j,j*t< m→f j= ∑a∈range (min t (m-j*t)),g (j*t+a)):
  loop f ((m+t-1)/t)=loop g m:=by
 have hk (n:ℕ):n≤(m+t-1)/t→loop f n=loop g (min m (n*t)):=by
  induction n with
  | zero=>simp[loop]
  | succ k ih=>
   intro he
   have ht':=(Nat.le_div_iff_mul_le ht).mp he
   rw[Nat.succ_mul] at ht'
   have hl:k*t< m:=by omega
   rw[loop,ih (by omega),min_eq_right hl.le,h k hl,mZW,mZW,
     Nat.succ_mul,show min m (k*t+t)=k*t+min t (m-k*t) by omega,sum_range_add]
 have ml:m≤(m+t-1)/t*t:=by
  have:=Nat.mod_add_div (m+t-1) t
  have:=Nat.mod_lt (m+t-1) ht
  rw[Nat.mul_comm]
  omega
 simpa only[min_eq_left ml] using hk _ le_rfl
theorem mZM(i d:ℕ)(hi:i≤92)(hd:d≤mZP i):mZL i d=band i d:=by
 let w:=368-4*i-3*d
 let t:=abb i d
 let m:=mZO i d+1
 have hc:i+d≤102:=by have:=hd.trans (Nat.min_le_left ..);omega
 have hw:4*i+3*d≤368:=by have:=hd.trans (Nat.min_le_right ..);omega
 have ht:0<t:=Nat.div_pos (by show w+1≤4096;unfold w;omega) (Nat.succ_pos _)
 have hv (c:ℕ) (h:c< m):valid i d c:=by
  change c< min (175-i-d) (min (204-2*i-2*d) (w/2))+1 at h
  unfold w at h;unfold valid;omega
 change loop (fun j=>mZU i d (min t (m-j*t)) (j*t)) ((m+t-1)/t)=loop (upper i d) m
 refine combine _ _ _ _ ht fun j hj=> ?_
 have ho:min t (m-j*t)*(w+1)≤4096:=
  (Nat.mul_le_mul_right _ (min_le_left ..)).trans (Nat.div_mul_le_self ..)
 have hh (a:ℕ) (ha:a< min t (m-j*t)):=hv (j*t+a) (by omega)
 rw[mZV i d _ _ hc hh (by omega) ho]
 refine sum_congr rfl fun a ha=> ?_
 obtain⟨h1,h2,h3⟩:=hh a (mem_range.mp ha)
 exact(mZ0 _ _ _ hc h1 h2 h3).symm
theorem mZT(i:ℕ)(hi:i≤92):mZS i=page i:=by
 rw[mZS,page,mZW,mZW]
 exact sum_congr rfl fun d hd=>mZM i d hi (Nat.le_of_lt_succ (mem_range.mp hd))
end mZK
end
section
namespace mZK
theorem mZ6:pass 4 2=3166046446084432648:=by decide+kernel
end mZK
end
section
namespace mZK
theorem mZ7:pass 6 2=2955526592237740512:=by decide+kernel
end mZK
end
section
namespace mZK
theorem mZ8:pass 8 3=4059536716473157604:=by decide+kernel
end mZK
end
section
namespace mZK
theorem mZ9:pass 11 3=3639111052761075564:=by decide+kernel
end mZK
end
section
namespace mZK
theorem m0a:pass 14 3=3249188209808568028:=by decide+kernel
end mZK
end
section
namespace mZK
theorem m0c:pass 21 5=3918380692325881628:=by decide+kernel
end mZK
end
section
namespace mZK
theorem m0d:pass 26 6=3683902281293865764:=by decide+kernel
end mZK
end
section
namespace mZK
theorem mZ4:pass 32 10=4155911691450648924:=by decide+kernel
end mZK
end
section
namespace mZK
theorem mZ5:pass 42 51=4031203457503188740:=by decide+kernel
end mZK
end
section
namespace mZK
theorem mZ2:pass 0 2=3616563385616252276:=by decide+kernel
end mZK
end
section
namespace mZK
theorem mZ3:pass 2 2=3386337043401388516:=by decide+kernel
end mZK
end
section
namespace mZK
theorem m0b:pass 17 4=3776098311759589404:=by decide+kernel
end mZK
end
section
namespace mZK
open Finset
theorem m0f(i d:ℕ):
  loop (len i d) (mZO i d+1) =
  (mZO i d+1)*(368-4*i-3*d+1-mZO i d):=by
 let w:=368-4*i-3*d
 let c:=mZO i d
 have hm:c≤w/2:=(Nat.min_le_right _ _).trans (Nat.min_le_right ..)
 have hk:loop (len i d) (c+1)+(c+1)*c=(c+1)*(w+1):=by
  have ht:=sum_range_id_mul_two (c+1)
  rw[Nat.add_sub_cancel] at ht
  rw[mZW, ←ht,sum_mul, ←sum_add_distrib]
  have eq:(∑j∈range (c+1),(len i d j+j*2))= ∑_j∈range (c+1),(w+1):=by
   refine sum_congr rfl fun j hj=> ?_
   have:=mem_range.mp hj
   change w-2*j+1+j*2=w+1
   omega
  rw[eq];simp
 rw[Nat.mul_sub]
 change loop (len i d) (c+1)=(c+1)*(w+1)-(c+1)*c
 omega
theorem m0e:loop (fun i=>loop (fun d=>loop (len i d)
  (mZO i d+1)) (mZP i+1)) 93=33343982:=by
 simp only[m0f]
 decide+kernel
theorem next{k n a v:ℕ}(h:loop mZS k=a)(h':pass k n=v):
  loop mZS (k+n)=a+v:=by
 rw[←h, ←h',pass,mZW,mZW,mZW,sum_range_add]
theorem ahA:loop page 93<20*(525*178276-14*46109)*704*33343982:=by
 have eq:loop page 93=loop mZS 93:=by
  rw[mZW,mZW]
  exact sum_congr rfl fun i hi=>(mZT i (by have:=mem_range.mp hi;omega)).symm
 have h0:loop mZS 0=0:=rfl
 have h1:=next h0 mZ2
 have h2:=next h1 mZ3
 have h3:=next h2 mZ6
 have h4:=next h3 mZ7
 have h5:=next h4 mZ8
 have h6:=next h5 mZ9
 have h7:=next h6 m0a
 have h8:=next h7 m0b
 have h9:=next h8 m0c
 have h10:=next h9 m0d
 have h11:=next h10 mZ4
 have h12:=next h11 mZ5
 have hx:loop mZS 93=43637805880715789608:=h12
 rw[eq,hx]
 decide
end mZK
end
end
section
section
open Finset
noncomputable section
namespace aaa.adI.Mix.m5r.Fast
open Raw aae be3
theorem lH2(x y:ℕ):low x y=min x y:=by change x-(x-y)=min x y;omega
theorem m5z(x y:ℕ):high x y=max x y:=by change y+(x-y)=max x y;omega
theorem step_eq(m s n:ℕ):step m s n=aOe m s n:=by
 simp only[step,aOe,lH2];rfl
theorem m5E(L:Line)(x y:ℕ):
  m5x x L.b L.c L.s L.e (L.f-y) L.t₀=L.aaK x y:=by
 simp only[m5x,dWr,lH2,Line.aaK,Line.t₀,asd.aQA.m0h,
  asd.bhn,asd.aaK,asd.limit]
 rfl
theorem m5D(L:Line)(B u a g z:ℕ):
  test L.b L.c L.s L.e L.f L.t₀ B u a g z=L.test B u a g z:=by
 apply Bool.eq_iff_iff.mpr
 simp only[test,Line.test,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,lH2]
 rw[and_assoc]
 exact and_congr_right fun _=>and_congr_right fun _=>
  iff_of_eq (congrArg (u≤ ·) (m5E L _ _))
theorem m5y(L:Line)(B u a g d:ℕ):
  cut L.b L.c L.s L.e L.f L.t₀ B u a g d=L.trim B u a g d:=by
 induction d with
 | zero=>rfl
 | succ d ih=>rw[cut,Line.trim,m5D,ih]
theorem front_eq(L:Line)(m B g:ℕ):
  front L.b L.c L.s L.e L.f L.t₀ m B (m5x m L.b L.c L.s L.e L.f L.t₀) g =
   L.front m B g:=by
 have he:m5x m L.b L.c L.s L.e L.f L.t₀=L.aaK m 0:=m5E L m 0
 rw[front,Line.front,he]
 simp only[Nat.ble_eq,m5y]
 rfl
theorem m0q(L:Line)(m B n i:ℕ):
  ap9 L.b L.c L.s L.e L.f L.t₀ m B n i=L.ap9 m B n i:=by
 simp only[ap9,Line.ap9,lH2,m5z,front_eq,Line.back]
 rfl
theorem mSy(L:Line)(m B n i:ℕ):
  rate L.b L.c L.s L.e L.f L.r m B n i=L.sum m B n i:=by
 have h:low (Nat.mul 2 L.r) (Nat.add L.r (low L.e L.c))=L.t₀:=by
  simp only[lH2,Line.t₀];rfl
 rw[rate]
 rw[h,m0q]
 simp only[m5w,m5v,dWr,step_eq,lH2,m5z,
  Line.sum,Line.left,Line.right,Line.small,Line.middle,Line.last,
  hMe,hMp,m5B,m5A,m5C,asd.limit]
 rfl
end aaa.adI.Mix.m5r.Fast
end
end
section
open Finset
noncomputable section
namespace aaa.adI.Mix.m5r.Fast
open Raw aae be3
structure Regular(T:m5r):Prop where
 m5s:T.W≤T.D
 m5t:2*T.W≤T.K
 aTs:T.N≤T.H
 width:4*T.N≤T.W
 pure:T.W≠103
theorem choice(T:m5r){i c d:ℕ}(ok:Regular T)(hp:i+d+c≤T.P)(hr:2*(i+d)+c≤T.R):
  T.bhC i c d=[(T.P,T.R)]:=by
 have e:i+c+d≤T.P∧2*i+c+2*d≤T.R:=by omega
 simp[bhC,m2j,ok.pure,e.1,e.2]
theorem allowed(T:m5r){i d c b:ℕ}(h:Regular T)(hi:i≤T.N)(hd:d≤T.H-i)
  (hw:4*i+b+2*c+3*d≤T.W):
  T.Ok i 0 b c d↔i+d+c≤T.P∧2*(i+d)+c≤T.R:=by
 constructor
 · intro he;unfold Ok at he;omega
 intro e
 have h0:=h.m5s
 have h1:=h.m5t
 have h2:=h.aTs
 unfold Ok
 rw[choice _ h e.1 e.2]
 refine⟨hi,?_,hw,?_,?_,?_,?_,by simp⟩<;>omega
def point(T:m5r)(i d c b:ℕ):=
 let w:=T.W-4*i-3*d
 let s:=i+d
 let g:=s+c+b
 let n:=low (T.D+1-g) (T.K+1-2*g)
 step (T.M*178276-(T.depth-1)*46109-g*132167) 132167 n +
 are*rate b c (w-2*c-b) (low T.H (T.R/2)-s) (T.P-(s+c))
  (T.R-(2*s+c)) T.M (T.K-2*g) n i
theorem dN2(T:m5r){i d c b:ℕ}(h:Regular T)
  (hp:i+d+c≤T.P)(hr:2*(i+d)+c≤T.R):
  point T i d c b=T.area i b c d+are*T.cost i b c d:=by
 let L:=T.aBV i b c d (T.P,T.R)
 have he:T.pick i b c d=(T.P,T.R):=by rw[pick,choice _ h hp hr];simp[m2n]
 have hg:i+d+c+b=i+b+c+d:=by omega
 have hw:T.W-4*i-3*d-2*c-b=L.s:=by unfold L aBV aQ9;dsimp only;omega
 have hd:min T.H (T.R/2)-(i+d)=L.e:=by unfold L aBV aQ9;dsimp only;omega
 have hp':T.P-(i+d+c)=L.f:=by simp only[L,aBV,aQ9,min_self];omega
 have hr':T.R-(2*(i+d)+c)=L.r:=by simp only[L,aBV,aQ9,min_self];omega
 have hn:low (T.D+1-(i+d+c+b)) (T.K+1-2*(i+d+c+b))=T.count i b c d:=by
  rw[lH2,hg,count]
 have hj:T.M*178276-(T.depth-1)*46109-(i+d+c+b)*132167 =
   T.af6 i-(b+c+d)*132167:=by unfold af6;omega
 have hb:T.K-2*(i+d+c+b)= T.K-2*i-2*(b+c+d):=by omega
 rw[point]
 rw[hn,hj,step_eq,lH2,hw,hd,hp',hr',hb,cost,he,m2w,area]
 congr 1
 exact congrArg (are * ·) (mSy L _ _ _ _)
theorem m5u(T:m5r){i d:ℕ}(h:Regular T)(hi:i≤T.N)(hd:d<(T.W-4*i)/3+1):
  d4m T i d=T.m2y i (T.area i) d+are*T.m2y i (T.cost i) d:=by
 have hh:=h.width
 let w:=T.W-4*i-3*d
 let s:=i+d
 change (if Nat.ble d (T.H-i) then
  loop (fun c=>
   if Nat.ble (s+c) T.P && Nat.ble (2*s+c) T.R then
    loop (point T i d c) (w-2*c+1)
   else 0) (w/2+1)
  else 0)=_
 simp only[m2y,Nat.ble_eq]
 by_cases he:d≤T.H-i
 · rw[if_pos he,if_pos he,if_pos he,loop_eq,loop_eq,loop_eq,mul_sum,←sum_add_distrib]
   refine sum_congr rfl fun c hc=> ?_
   simp only[Bool.and_eq_true,Nat.ble_eq]
   by_cases ht:s+c≤T.P∧2*s+c≤T.R
   · rw[if_pos ht,loop_eq,loop_eq,loop_eq,mul_sum,←sum_add_distrib]
     refine sum_congr rfl fun b hb=> ?_
     have hw:4*i+b+2*c+3*d≤T.W:=by
      have:=mem_range.mp hc;have:=mem_range.mp hb;unfold w at *;omega
     have ha:=(allowed T (b:=b) (c:=c) h hi he hw).mpr ht
     rw[clipped,clipped,if_pos ha,if_pos ha,dN2 T h ht.1 ht.2]
   · rw[if_neg ht,loop_eq,loop_eq,mul_sum,←sum_add_distrib]
     exact(sum_eq_zero fun b _=>by
      have ha:¬ T.Ok i 0 b c d:=by intro hq;unfold Ok at hq;unfold s at ht;omega
      simp only[clipped,if_neg ha,mul_zero,zero_add]).symm
 · simp[he]
theorem dXX(T:m5r)(h:Regular T){i:ℕ}(hi:i≤T.N):
  axa T i=T.size i+are*T.aav i:=by
 rw[←blU,←a5q,axa]
 unfold rows
 rw[loop_eq,loop_eq,loop_eq,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun d hd=>m5u T h hi (mem_range.mp hd)
theorem win(T:m5r)(h:Regular T)(A B:ℕ)
  (check:total T=A+are*B)(ha:A<are)(hb:262144*B<A):
  262144*(∑i∈range (T.N+1),T.aav i) < ∑i∈range (T.N+1),T.size i:=by
 have hh:total T=(∑i∈range (T.N+1),T.size i)+are*∑i∈range (T.N+1),T.aav i:=by
  rw[total,loop_eq,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i hi=>dXX T h (Nat.le_of_lt_succ (mem_range.mp hi))
 unfold are at *
 omega
end aaa.adI.Mix.m5r.Fast
end
end
section
open Finset
noncomputable section
namespace aaa.adI.Mix.m5r.Fast
open Raw aae
theorem m52(T:m5r)(i:ℕ):run T (i*rowSpan T) (rowSpan T)=axa T i:=by
 have hp:0<rowSpan T:=Nat.succ_pos _
 rw[run,axa,loop_eq,loop_eq]
 change _= ∑d∈range ((T.W-4*i)/3+1),d4m T i d
 have he (d:ℕ) (hd:d<rowSpan T):
   entry T (i*rowSpan T+d)=if d≤(T.W-4*i)/3 then d4m T i d else 0:=by
  change (if Nat.ble ((i*rowSpan T+d)%rowSpan T) ((T.W-4*((i*rowSpan T+d)/rowSpan T))/3)
    then d4m T ((i*rowSpan T+d)/rowSpan T) ((i*rowSpan T+d)%rowSpan T) else 0)=_
  rw[mul_comm i,add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hd,zero_add,
   Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  simp only[Nat.ble_eq]
 have hk:(T.W-4*i)/3+1≤rowSpan T:=by change _≤T.W/3+1;omega
 symm
 refine Eq.trans ?_ (sum_subset (range_mono hk) ?_)
 · refine sum_congr rfl fun d hd=> ?_
   have hd':=mem_range.mp hd
   exact((he d (by omega)).trans (if_pos (by omega))).symm
 intro d hd h
 have hd':=mem_range.mp hd
 have h':=mt mem_range.mpr h
 exact(he d hd').trans (if_neg (by omega))
theorem m51(T:m5r)(s n:ℕ):
  loop (entry T) (s+n)=loop (entry T) s+run T s n:=by
 rw[run,loop_eq,loop_eq,loop_eq,sum_range_add]
 rfl
theorem g6D(T:m5r)(k:ℕ):
  loop (entry T) (k*rowSpan T)=loop (axa T) k:=by
 induction k with
 | zero=>simp[loop]
 | succ k ih=>rw[Nat.succ_mul,m51,ih,m52,loop]
theorem next{T:m5r}{s n a v:ℕ}
  (h:loop (entry T) s=a)(h':run T s n=v):loop (entry T) (s+n)=a+v:=by
 rw[m51,h,h']
end aaa.adI.Mix.m5r.Fast
end
end
section
namespace aaa.adI.Mix.m5r
theorem m5O:Fast.run m5H 0 22=126403921032835944052758:=by decide+kernel
end aaa.adI.Mix.m5r
end
section
namespace aaa.adI.Mix.m5r
theorem m5P:Fast.run m5H 22 26=104013241027499437726418:=by decide+kernel
end aaa.adI.Mix.m5r
end
section
namespace aaa.adI.Mix.m5r
theorem m5T:Fast.run m5H 48 28=92113184024210082335334:=by decide+kernel
end aaa.adI.Mix.m5r
end
section
namespace aaa.adI.Mix.m5r
theorem m5U:Fast.run m5H 76 29=82473496021558078797815:=by decide+kernel
end aaa.adI.Mix.m5r
end
section
namespace aaa.adI.Mix.m5r
theorem m5R:Fast.run m5H 356 67=43634261011468598167299:=by decide+kernel
end aaa.adI.Mix.m5r
end
section
namespace aaa.adI.Mix.m5r
theorem m5S:Fast.run m5H 423 153=33587285008786295760907:=by decide+kernel
end aaa.adI.Mix.m5r
end
section
namespace aaa.adI.Mix.m5r
theorem m5X:Fast.run m5H 165 31=60626488015853725902063:=by decide+kernel
end aaa.adI.Mix.m5r
end
section
open Finset
noncomputable section
namespace aaa.adI.Mix.m5r
open Raw aae
theorem m55:
  262144*(∑i∈range (m5H.N+1),m5H.aav i) < ∑i∈range (m5H.N+1),m5H.size i:=by
 have h0:loop (Fast.entry m5H) 0=0:=rfl
 have h1:=Fast.next h0 m5O
 have h2:=Fast.next h1 m5P
 have h3:=Fast.next h2 m5T
 have h4:=Fast.next h3 m5U
 have h5:=Fast.next h4 m5V
 have h6:=Fast.next h5 m5W
 have h7:=Fast.next h6 m5X
 have h8:=Fast.next h7 m5Y
 have h9:=Fast.next h8 m5Z
 have h10:=Fast.next h9 m50
 have h11:=Fast.next h10 m5Q
 have h12:=Fast.next h11 m5R
 have h13:=Fast.next h12 m5S
 have hT:Fast.Regular m5H:=by constructor<;>decide
 apply Fast.win m5H hT 233137520070126 889303849 _ (by decide) (by decide)
 exact(Fast.g6D m5H (m5H.N+1)).symm.trans h13
end aaa.adI.Mix.m5r
end
end
end
