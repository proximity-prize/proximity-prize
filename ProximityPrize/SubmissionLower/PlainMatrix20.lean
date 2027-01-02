import ProximityPrize.SubmissionLower.BranchGrid20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 127000000
set_option maxRecDepth 90000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
/-! Unmarked intervals with optional cuts selected by the excess of the top slope. -/
namespace aaa.adI.bGf.py0
open aap aap.bF8
inductive nhY where
 | flat (δ:ℕ)
 | cuts (tab:List (ℕ×ℕ))
structure Row where
 a:ℕ
 w:ℕ
 l:ℕ
 m:ℕ
 e:ℕ
 j:ℕ
 aav:nhY
 o:aiH
def test(b u i:ℕ)(r:Row)(g:ℕ)(v:ℕ×ℕ):=
 c6Y.as3 b u g v.1 r.a r.w r.l r.o.cap i ⟨r.m,r.e,r.j,v.2⟩
def ajs(b u i:ℕ)(r:Row):Bool:=
 match r.aav with
 | .flat δ=>Block.dZq b u r.a r.w r.l r.o.cap i ⟨r.m,r.e,r.j,δ⟩
 | .cuts tab=>aaq.check (fun g=>test b u i r g (tab.getD g (0,0))) (u+1)
def valid(b u p i:ℕ)(aQ9:ai8)(r:Row):Bool:=
 r.o.dcB aQ9 b u r.a r.w r.l r.e p 0 && decide (r.a≤r.l) && ajs b u i r
variable{d mult top b u i j p N:ℕ}{f:dFG}{aQ9:ai8}{r:Row}
theorem pGP(hv:ajs b u i r=true)(g:ℕ)(hg:g≤u):
  ∃y δ,c6Y.as3 b u g y r.a r.w r.l r.o.cap i ⟨r.m,r.e,r.j,δ⟩=true:=by
 unfold ajs at hv
 split at hv
 · rename_i δ _
   exact⟨0,δ,hv⟩
 · rename_i tab _
   exact⟨_,_,aaq.checked hv (Nat.lt_succ_of_le hg)⟩
theorem gV2(h:cfA.Info d mult top b u N p aQ9)(hv:valid b u p i aQ9 r=true):
  cfA.Scope d mult top b u N 0 i r.j 0 0 (dSf b u):=by
 intro L h₀ x s U hf hh hl hr hm hn hd hg
 obtain⟨ok,h₁,h₂,he⟩:=h
 simp only[valid,Bool.and_eq_true,decide_eq_true_eq] at hv
 obtain⟨⟨hs,ha⟩,hc⟩:=hv
 refine⟨p,aQ9,ok,h₁,h₂,⟨r.a,r.w,r.l,r.m,r.e,0,r.o,⟨0,0,0⟩,hs,.inr ⟨ha,?_,?_⟩⟩,he⟩
 · obtain⟨y,δ,hx⟩:=pGP hc 0 (Nat.zero_le u)
   exact(c6Y.dZo ha hx hf hh hl hr hd).1
 · intro g hle
   obtain⟨y,δ,hx⟩:=pGP hc g hle
   exact⟨y,δ,(c6Y.dZo ha hx hf hh hl hr hd).2⟩
def dLS(d mult top b u j:ℕ)(f:dFG):ℕ→ List Row→Bool
 | _,[]=>false
 | i,r :: adu=>
  valid b u f.p i (f.dFX d mult top b u) r &&
   if adu.isEmpty then decide (r.j=j) else dLS d mult top b u j f (r.j+1) adu
theorem cover{xs:List Row}(h:f.dFW d mult top b u N=true)
  (hx:dLS d mult top b u j f i xs=true):
  cfA.Scope d mult top b u N 0 i j 0 0 (dSf b u):=by
 induction xs generalizing i with
 | nil=>simp[dLS] at hx
 | cons r adu ih=>
  rw[dLS,Bool.and_eq_true] at hx
  have ht:=gV2 (dFG.dFV h) hx.1
  split at hx
  · have he:r.j=j:=of_decide_eq_true hx.2
    rwa[←he]
  exact ht.bHP (ih hx.2)
theorem aKV(f:dFG)(xs:List Row)(h:f.dFW d mult top b u N=true)
  (hx:dLS d mult top b u j f i xs=true):Low d mult top b u N i j:=
 cfv (cover h hx)
end aaa.adI.bGf.py0
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aap.pGQ
open aap Biv
/- The exact residue-class proof from the earlier PrefProof, used only
   to speed up the original rebate on the current tiers. -/
private def ihR(q r:ℕ):ℕ×ℕ:=
 let a:=(q+5)*(q+6)*(q+7)/6
 let b:=(q+4)*(q+5)*(q+6)/6
 let c:=(q+3)*(q+4)*(q+5)/6
 let d:=(q+5)*(q+6)*(q+7)*(q+8)/24
 let e:=(q+4)*(q+5)*(q+6)*(q+7)/24
 let f:=(q+3)*(q+4)*(q+5)*(q+6)/24
 let g:=(q+2)*(q+3)*(q+4)*(q+5)/24
 match r with
 | 0=>(a*1+(b*19+c*16),d*0+(e*65+(f*245+g*86)))
 | 1=>(a*2+(b*23+c*11),d*1+(e*97+(f*244+g*54)))
 | 2=>(a*4+(b*25+c*7),d*4+(e*134+(f*227+g*31)))
 | 3=>(a*7+(b*25+c*4),d*10+(e*173+(f*197+g*16)))
 | 4=>(a*11+(b*23+c*2),d*21+(e*208+(f*160+g*7)))
 | _=>(a*16+(b*19+c*1),d*38+(e*236+(f*119+g*3)))
private def ihl(w:ℕ):ℕ×ℕ:=
 if 4≤w/6 then ihR (w/6-4) (w%6) else (asS 0 w,asS 1 w)
private theorem iho(w:ℕ):
  ihl w=(asS 0 w,asS 1 w):=by
 unfold ihl
 split
 · next hn=>
    obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le' hn
    have hr:=Nat.mod_lt w (by decide:0<6)
    unfold asS
    rw[hq,Nat.add_sub_cancel]
    generalize w%6=r at *
    interval_cases r<;>rfl
 · rfl
private def igN(a w:ℕ):=
 let t:=ihl w
 (a+1)*t.1-t.2
private theorem igO(a w:ℕ):igN a w=aiJ a w:=by
 simp only[igN,iho,aiJ]
private def ihD(a w j:ℕ):=
 let d:=w-j
 (2*igN (a-d) j+d*(igN a j+igN (a-d+1) j)
  -d*(igN (a-1) (j-1)+igN (a-d) (j-1)))/2
private theorem ihE(a w j:ℕ):ihD a w j=aje a w j:=by
 simp only[ihD,igO,aje]
open Finset
private theorem igM{a w:ℕ}(h:w≤a):
  aiJ a w+asS 1 w=(a+1)*asS 0 w:=by
 rw[←aGo h,aHd,←asT (by decide),←asT (by decide),
  mul_sum,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have:=(aGT hx).trans h
 rw[pow_one,pow_zero,mul_one]
 omega
private theorem ihC{a w j:ℕ}(h₁:0<j)(h₂:j≤w)(h₃:w≤a)
  {T G D E:ℕ}
  (ht:T=2*asS 0 j)(hg:G=2*asS 1 j)
  (hd:D+asS 0 (j-1)=asS 0 j)
  (he:E+2*asS 1 (j-1)=2*asS 1 j):
  ((a+1)*T+(w-j)*(a+1+(a-(w-j)))*D-(G+(w-j)*E))/2=aje a w j:=by
 rw[ht,hg]
 have c₁:=igM (by omega:j≤a-(w-j))
 have c₂:=igM (by omega:j≤a)
 have c₃:=igM (by omega:j≤a-(w-j)+1)
 have c₄:=igM (by omega:j-1≤a-1)
 have c₅:=igM (by omega:j-1≤a-(w-j))
 rw[show a-1+1=a by omega] at c₄
 have c₆:a=(a-(w-j))+(w-j):=by omega
 have hsub {x y z t:ℕ} (h:x+t=z+y):x-y=z-t:=by omega
 unfold aje
 apply congrArg (· / 2)
 apply hsub
 linear_combination (w-j)*c₄+(w-j)*c₅-2*c₁-(w-j)*c₂-(w-j)*c₃ +
  (w-j)*(a+1+(a-(w-j)))*hd-(w-j)*he+2*(asS 0 j)*c₆
/- The binomial expansions of the first two moments follow the RouteHorner
   formulas of the 71.18 contributors. Doubling removes the denominator. -/
private def igY(q r:ℕ):ℕ×ℕ:=
 match r with
 | 0=>((((12*q+165)*q+755)*q+1150),((((33*q+587)*q+3908)*q+11542)*q+12760))
 | 1=>((((12*q+171)*q+811)*q+1280),((((33*q+609)*q+4207)*q+12893)*q+14790))
 | 2=>((((12*q+177)*q+869)*q+1420),((((33*q+631)*q+4517)*q+14347)*q+17060))
 | 3=>((((12*q+183)*q+929)*q+1570),((((33*q+653)*q+4838)*q+15906)*q+19580))
 | 4=>((((12*q+189)*q+991)*q+1730),((((33*q+675)*q+5170)*q+17574)*q+22370))
 | _=>((((12*q+195)*q+1055)*q+1900),((((33*q+697)*q+5513)*q+19353)*q+25440))
private theorem ihS(n:ℕ):6*(n*(n+1)*(n+2)/6)=n*(n+1)*(n+2):=by
 apply Nat.mul_div_cancel'
 rw[show n*(n+1)*(n+2)=n.ascFactorial 3 from by
    simp only[Nat.ascFactorial,Nat.add_zero];ring]
 exact Nat.factorial_dvd_ascFactorial n 3
private theorem ig5(n:ℕ):24*(n*(n+1)*(n+2)*(n+3)/24)=n*(n+1)*(n+2)*(n+3):=by
 apply Nat.mul_div_cancel'
 rw[show n*(n+1)*(n+2)*(n+3)=n.ascFactorial 4 from by
    simp only[Nat.ascFactorial,Nat.add_zero];ring]
 exact Nat.factorial_dvd_ascFactorial n 4
private theorem igZ(q r:ℕ):igY q r= (2*(ihR q r).1,2*(ihR q r).2):=by
 have h3(p a b c:ℕ)
   (he:3*p=(q+5)*(q+6)*(q+7)*a+((q+4)*(q+5)*(q+6)*b+(q+3)*(q+4)*(q+5)*c)):
   p=2*((q+5)*(q+6)*(q+7)/6*a+((q+4)*(q+5)*(q+6)/6*b+(q+3)*(q+4)*(q+5)/6*c)):=by
  apply Nat.mul_left_cancel (by decide:0<3)
  rw [he]
  conv_lhs => rw [←ihS (q+5),←ihS (q+4),←ihS (q+3)]
  ring
 have h4(p a b c d:ℕ)
   (he:12*p=(q+5)*(q+6)*(q+7)*(q+8)*a+((q+4)*(q+5)*(q+6)*(q+7)*b+
    ((q+3)*(q+4)*(q+5)*(q+6)*c+(q+2)*(q+3)*(q+4)*(q+5)*d))):
   p=2*((q+5)*(q+6)*(q+7)*(q+8)/24*a+((q+4)*(q+5)*(q+6)*(q+7)/24*b+
    ((q+3)*(q+4)*(q+5)*(q+6)/24*c+(q+2)*(q+3)*(q+4)*(q+5)/24*d))):=by
  apply Nat.mul_left_cancel (by decide:0<12)
  rw [he]
  conv_lhs => rw [←ig5 (q+5),←ig5 (q+4),←ig5 (q+3),←ig5 (q+2)]
  ring
 by_cases hr:r<5
 · interval_cases r <;> apply Prod.ext <;> first | apply h3 <;> simp only [igY] <;> ring | apply h4 <;> simp only [igY] <;> ring
 obtain ⟨r,rfl⟩:∃i,r=i+5:=⟨r-5,by omega⟩
 apply Prod.ext <;> first | apply h3 <;> simp only [igY] <;> ring | apply h4 <;> simp only [igY] <;> ring
private theorem ig0(j:ℕ)(h:24≤j):
  (igY (j/6-4) (j%6)).1=2*asS 0 j ∧
  (igY (j/6-4) (j%6)).2=2*asS 1 j:=by
 have hh:=iho j
 rw[ihl,if_pos (by omega:4≤j/6)] at hh
 rw[igZ,hh]
 exact⟨rfl,rfl⟩
local infixl:65 " +ₛ " => Nat.add
local infixl:65 " -ₛ " => Nat.sub
local infixl:70 " *ₛ " => Nat.mul
local infixl:70 " /ₛ " => Nat.div
local infixl:70 " %ₛ " => Nat.mod
private def ihg{α:Type}(x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
private theorem ihh{α:Type}(x:ℕ)(f:ℕ→α):ihg x f=f x:=rfl
private def ihM(a d q r:ℕ):ℕ:=
 match r with
 | 0=>((a +ₛ 1) *ₛ (((12 *ₛ q +ₛ 201) *ₛ q +ₛ 1121) *ₛ q +ₛ 2082) +ₛ d *ₛ (a +ₛ 1 +ₛ (a -ₛ d)) *ₛ ((3 *ₛ q +ₛ 33) *ₛ q +ₛ 91) -ₛ (((((33 *ₛ q +ₛ 719) *ₛ q +ₛ 5867) *ₛ q +ₛ 21251) *ₛ q +ₛ 28830) +ₛ d *ₛ (((22 *ₛ q +ₛ 354) *ₛ q +ₛ 1898) *ₛ q +ₛ 3390))) /ₛ 2
 | 1=>((a +ₛ 1) *ₛ (((12 *ₛ q +ₛ 207) *ₛ q +ₛ 1189) *ₛ q +ₛ 2274) +ₛ d *ₛ (a +ₛ 1 +ₛ (a -ₛ d)) *ₛ ((3 *ₛ q +ₛ 34) *ₛ q +ₛ 96) -ₛ (((((33 *ₛ q +ₛ 741) *ₛ q +ₛ 6232) *ₛ q +ₛ 23266) *ₛ q +ₛ 32532) +ₛ d *ₛ (((22 *ₛ q +ₛ 365) *ₛ q +ₛ 2015) *ₛ q +ₛ 3702))) /ₛ 2
 | 2=>((a +ₛ 1) *ₛ (((12 *ₛ q +ₛ 213) *ₛ q +ₛ 1259) *ₛ q +ₛ 2478) +ₛ d *ₛ (a +ₛ 1 +ₛ (a -ₛ d)) *ₛ ((3 *ₛ q +ₛ 35) *ₛ q +ₛ 102) -ₛ (((((33 *ₛ q +ₛ 763) *ₛ q +ₛ 6608) *ₛ q +ₛ 25406) *ₛ q +ₛ 36588) +ₛ d *ₛ (((22 *ₛ q +ₛ 376) *ₛ q +ₛ 2140) *ₛ q +ₛ 4056))) /ₛ 2
 | 3=>((a +ₛ 1) *ₛ (((12 *ₛ q +ₛ 219) *ₛ q +ₛ 1331) *ₛ q +ₛ 2694) +ₛ d *ₛ (a +ₛ 1 +ₛ (a -ₛ d)) *ₛ ((3 *ₛ q +ₛ 36) *ₛ q +ₛ 108) -ₛ (((((33 *ₛ q +ₛ 785) *ₛ q +ₛ 6995) *ₛ q +ₛ 27673) *ₛ q +ₛ 41010) +ₛ d *ₛ (((22 *ₛ q +ₛ 387) *ₛ q +ₛ 2267) *ₛ q +ₛ 4422))) /ₛ 2
 | 4=>((a +ₛ 1) *ₛ (((12 *ₛ q +ₛ 225) *ₛ q +ₛ 1405) *ₛ q +ₛ 2922) +ₛ d *ₛ (a +ₛ 1 +ₛ (a -ₛ d)) *ₛ ((3 *ₛ q +ₛ 37) *ₛ q +ₛ 114) -ₛ (((((33 *ₛ q +ₛ 807) *ₛ q +ₛ 7393) *ₛ q +ₛ 30071) *ₛ q +ₛ 45822) +ₛ d *ₛ (((22 *ₛ q +ₛ 398) *ₛ q +ₛ 2398) *ₛ q +ₛ 4812))) /ₛ 2
 | _=>((a +ₛ 1) *ₛ (((12 *ₛ q +ₛ 231) *ₛ q +ₛ 1481) *ₛ q +ₛ 3162) +ₛ d *ₛ (a +ₛ 1 +ₛ (a -ₛ d)) *ₛ ((3 *ₛ q +ₛ 38) *ₛ q +ₛ 120) -ₛ (((((33 *ₛ q +ₛ 829) *ₛ q +ₛ 7802) *ₛ q +ₛ 32602) *ₛ q +ₛ 51036) +ₛ d *ₛ (((22 *ₛ q +ₛ 409) *ₛ q +ₛ 2531) *ₛ q +ₛ 5214))) /ₛ 2
private def ihA(a w j:ℕ):ℕ:=
 ihg j fun j=>
 if 30≤j∧j≤w∧w≤a then
  ihg (j /ₛ 6 -ₛ 5) fun q=>ihM a (w -ₛ j) q (j %ₛ 6)
 else ihD a w j
theorem ihB(a w j:ℕ):ihA a w j=aje a w j:=by
 unfold ihA
 simp only[ihh]
 split
 · next h=>
    obtain⟨hp,hw,ha⟩:=h
    obtain⟨ht,hg⟩:=ig0 j (by omega)
    obtain⟨hf,hk⟩:=ig0 (j-1) (by omega)
    change ihM a (w-j) (j/6-5) (j%6)=_
    generalize hq:j/6-5=q at *
    generalize hr:j%6=r at *
    have hl:r≤5:=by omega
    rw[show j/6-4=q+1 by omega] at ht hg
    rw[show(j-1)/6-4=(if r=0 then q else q+1) by split<;>omega,
     show(j-1)%6=(if r=0 then 5 else r-1) by split<;>omega] at hf hk
    change ihM a (w-j) q r=_
    have hadd (x y:ℕ):Nat.add x y=x+y:=rfl
    have hmul (x y:ℕ):Nat.mul x y=x*y:=rfl
    interval_cases r <;>
     apply ihC (by omega:0<j) hw ha <;>
     first
     | (apply Nat.mul_left_cancel (by decide:0<2);rw[Nat.mul_add,←hf,←ht])
     | (rw[←hk,←hg])
     | (rw[←ht])
     | (rw[←hg])
    all_goals
     simp only[igY,hadd,hmul, ↓reduceIte,Nat.reduceEqDiff,Nat.reduceSub]
     ring
 · exact ihE a w j
def ihK(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  let s:=aiH.stop w u q p.1
  (if q<s then (ihA a w s-ihA (a-b) (w-u) (s-q))*(aiH.first z ps-p.2)
   else 0)+ihK a w b u z q ps
theorem ihL(a w b u z q:ℕ)(xs:List (ℕ×ℕ)):
  ihK a w b u z q xs=aiH.fui a w b u z q xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>simp only[ihK,aiH.fui,ihB,ih]
end aaa.aap.pGQ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI.bGf.py0
open aap aap.bF8 Biv aab Biv.dFC aap.pGQ
/-- Reconstruct the least nonnegative bound simultaneously covering
    every order in the given range. -/
def pGR(f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=>atom (f n) fun x=>atom (pGR f n) fun y=>max x y
private theorem pG7(f g:ℕ→ℕ)(n h:ℕ):
  decide (pGR (fun j=>f j-g j) n≤h) =
   aaq.check (fun j=>decide (f j≤h+g j)) n:=by
 induction n with
 | zero=>simp[pGR,aaq.check]
 | succ n ih=>
  rw[aaq.check,←ih]
  change decide (max (f n-g n) (pGR (fun j=>f j-g j) n)≤h)=_
  apply Bool.eq_iff_iff.mpr
  simp only[Bool.and_eq_true,decide_eq_true_eq,max_le_iff]
  omega
def hHP(b u a w m e:ℕ):=
 pGR (fun j=>dF1 a w (m-e*j)-dF1 (a-b) (w-u) (m-(e+1)*j)) (b+u+1)
def m7y(b u a w z q:ℕ)(ps:List (ℕ×ℕ)):=
 pGR (fun i=>(aiJ a w-aiJ (a-b) (w-u))*z -
  ihK a w b u z (i+3) ps) (min u q-2)
private def pG0(row:ai8)(b u a w l e p ajE k y:ℕ):Bool:=
 decide (ajE=0∨(100*b*a*a<2130706433*(k+1)*(k+1) ∧
  (2130706433+1)*l≤ajE*(k+1))) &&
 cfA.cfE row b u a w l e p k y
private def pG1(o:aiH)(row:ai8)(b u a w l e p ajE:ℕ):Bool:=
 decide (0<e∧0<a∧w≤a∧u≤w∧w-u≤a-b∧b*a<2130706433 ∧
  l<4000000∧0<row.mult) &&
 (aiH.valid o.z o.levels && decide (m7y b u a w o.z row.q o.levels≤o.cap)) &&
 pG0 row b u a w l e p ajE (row.q*w/(6*row.mult)) o.z &&
 o.levels.all (fun t=>
  let k:=t.1/row.mult
  decide (t.1+1≤row.mult*(k+1)) && pG0 row b u a w l e p ajE k t.2)
private theorem pG2:pG1=aiH.dcB:=by
 funext o row b u a w l e p ajE
 unfold pG1 m7y
 rw[pG7]
 simp only[ihL]
 rfl
private def pGY(b u a w m e δ:ℕ):=
 let n:=max m (a-b+2*(w-u))
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  decide (dF1 (a-b) (w-u) n≤n*aiJ (a-b) (w-u)-aFQ (a-b) (w-u)) &&
  decide (hHP b u a w m e≤δ)
private theorem pGZ(b u a w m e δ:ℕ):
  pGY b u a w m e δ=aTF b u a w m e δ:=by
 simp only[pGY,aTF,hHP,hot,dF2]
 rw[pG7]
private def pGU(b u a w l c i:ℕ)(z:Block):Bool:=
 let m:=z.depth
 let e:=z.scale
 let j:=z.top
 let δ:=z.charge
 decide ((i=(131071+891)*b∨132167*b≤ i)∧132167*b≤j ∧
  e*(j+178276-131071-891)+j+131071*(a-b)≤m*178276) &&
  corner b u a w l m e δ c i 891 &&
  corner b u a w l m e δ c (max i (132167*b)) 1096 &&
  corner b u a w l m e δ c j 891 &&
  corner b u a w l m e δ c j 1096 &&
  pGY b u a w m e δ
private theorem pGV:pGU=Block.dZq:=by
 funext b u a w l c i z
 simp only[pGU,Block.dZq,pGZ]
private def pGW(b u g y a w l c i:ℕ)(x:Block):Bool:=
 if y=0 then pGU b u a w l c i x else
 let r:=a+w-y
 let t:=b+g
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (a≤r∧a-b≤r-t∧(i=131962*b∨132167*b≤ i)∧132167*b≤j ∧
  e*(j+178276-131071-891)+j+131071*(a-b)≤m*178276) &&
 adH.ready a w w w r && adH.ready (a-b) (w-u) (w-u) (w-u) (r-t) &&
 adH.bkd b u a w w w r u u t l m e δ c i 891 &&
 adH.bkd b u a w w w r u u t l m e δ c (max i (132167*b)) 1096 &&
 adH.bkd b u a w w w r u u t l m e δ c j 891 &&
 adH.bkd b u a w w w r u u t l m e δ c j 1096 &&
 adH.pG3 b u a w r t m e δ
private theorem pGX:pGW=c6Y.as3:=by
 funext b u g y a w l c i x
 simp only[pGW,c6Y.as3,pGV,adH.pG4]
private def pGS(b u i:ℕ)(r:Row):Bool:=
 match r.aav with
 | .flat δ=>pGU b u r.a r.w r.l r.o.cap i ⟨r.m,r.e,r.j,δ⟩
 | .cuts tab=>aaq.check (fun g=>
   let v:=tab.getD g (0,0)
   pGW b u g v.1 r.a r.w r.l r.o.cap i ⟨r.m,r.e,r.j,v.2⟩) (u+1)
private theorem pGT:pGS=ajs:=by
 funext b u i r
 cases h:r.aav<;>simp only[pGS,ajs,h,test,pGX,pGV]
def pG5(d mult top b u j:ℕ)(f:dFG):ℕ→ List Row→Bool
 | _,[]=>false
 | i,r :: adu=>
  (pG1 r.o (f.dFX d mult top b u) b u r.a r.w r.l r.e f.p 0 &&
   decide (r.a≤r.l) && pGS b u i r) &&
   if adu.isEmpty then decide (r.j=j) else pG5 d mult top b u j f (r.j+1) adu
theorem pG6(d mult top b u j:ℕ)(f:dFG)(i:ℕ)(xs:List Row):
  pG5 d mult top b u j f i xs=dLS d mult top b u j f i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons r adu ih=>simp only[pG5,dLS,valid,pGT,pG2,ih]

/- The matrix stores each pair of envelope values by construction.
   Keep all corner and tier tests but omit the comparison of each
   computed envelope with a second copy of the same expression. -/
private def hG7 (o : aiH) (row : ai8) (b u a w l e p ajE : ℕ) : Bool :=
  decide (0<e ∧ 0<a ∧ w≤a ∧ u≤w ∧ w-u≤a-b ∧ b*a<2130706433 ∧
    l<4000000 ∧ 0<row.mult) &&
  (aiH.valid o.z o.levels) &&
  pG0 row b u a w l e p ajE (row.q*w/(6*row.mult)) o.z &&
  o.levels.all (fun t =>
    let k := t.1/row.mult
    decide (t.1+1 ≤ row.mult*(k+1)) && pG0 row b u a w l e p ajE k t.2)

private def hotMeter20 (b u a w m e δ : ℕ) :=
  let n := max m (a-b+2*(w-u))
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b) &&
    decide (dF1 (a-b) (w-u) n ≤ n*aiJ (a-b) (w-u)-aFQ (a-b) (w-u))

private def hotBlock20 (b u a w l c i : ℕ) (z : Block) : Bool :=
  let m := z.depth
  let e := z.scale
  let j := z.top
  let δ := z.charge
  decide ((i=(131071+891)*b ∨ 132167*b≤ i) ∧ 132167*b≤j ∧
    e*(j+178276-131071-891)+j+131071*(a-b)≤m*178276) &&
    corner b u a w l m e δ c i 891 &&
    corner b u a w l m e δ c (max i (132167*b)) 1096 &&
    corner b u a w l m e δ c j 891 &&
    corner b u a w l m e δ c j 1096 &&
    hotMeter20 b u a w m e δ

private def hotBill20 (b u i : ℕ) (r : Row) : Bool :=
  match r.aav with
  | .flat δ => hotBlock20 b u r.a r.w r.l r.o.cap i ⟨r.m,r.e,r.j,δ⟩
  | .cuts tab => aaq.check (fun g =>
      let v := tab.getD g (0,0)
      pGW b u g v.1 r.a r.w r.l r.o.cap i ⟨r.m,r.e,r.j,v.2⟩) (u+1)

def oneTally20 (d mult top b u j : ℕ) (f : dFG) : ℕ → List Row → Bool
  | _, [] => false
  | i, r :: adu =>
    (hG7 r.o (f.dFX d mult top b u) b u r.a r.w r.l r.e f.p 0 &&
     decide (r.a ≤ r.l) && hotBill20 b u i r) &&
      if adu.isEmpty then decide (r.j=j) else oneTally20 d mult top b u j f (r.j+1) adu


def ExactEntry20 (top b u : ℕ) (r : Row) : Prop :=
  m7y b u r.a r.w r.o.z top r.o.levels = r.o.cap ∧
  ∀ δ, r.aav = nhY.flat δ → hHP b u r.a r.w r.m r.e = δ

private theorem oneSlide20 (top b u : ℕ) (r : Row) (ex : ExactEntry20 top b u r)
    (d mult : ℕ) (f : dFG) :
    hG7 r.o (f.dFX d mult top b u) b u r.a r.w r.l r.e f.p 0 =
    pG1 r.o (f.dFX d mult top b u) b u r.a r.w r.l r.e f.p 0 := by
  have h : (f.dFX d mult top b u).q = top := rfl
  simp only [hG7,pG1,h,ex.1,le_refl,decide_true,Bool.and_true]

private theorem oneBill20 (top b u i : ℕ) (r : Row) (ex : ExactEntry20 top b u r) :
    hotBill20 b u i r = pGS b u i r := by
  unfold hotBill20 pGS
  cases he : r.aav with
  | cuts tx => rfl
  | flat δ =>
    simp only [hotBlock20,pGU,hotMeter20,pGY,ex.2 δ he,
      le_refl,decide_true,Bool.and_true]

theorem oneTally20_eq (d mult top b u j : ℕ) (f : dFG) (i : ℕ) (xs : List Row)
    (he : ∀ r∈xs, ExactEntry20 top b u r) :
    oneTally20 d mult top b u j f i xs = pG5 d mult top b u j f i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons r xs ih =>
    have er := he r (List.mem_cons_self ..)
    have ex : ∀ s∈xs, ExactEntry20 top b u s := fun s h => he s (List.mem_cons_of_mem r h)
    rw [oneTally20,pG5,oneSlide20 top b u r er,oneBill20 top b u i r er,ih _ ex]

end aaa.adI.bGf.py0
end
end
end
section
noncomputable section
namespace aaa.adI.bGf.py0
open aap Biv.dFC
/- The abscissa formula is exact for the selected lanes. We store the
first two increments and then biased second differences. The final height
is the roof, so it does not contribute another abscissa. -/
private def dFD(q t w n k:ℕ):
  ℕ→ℕ→ℕ→ℕ→ℕ→ℕ×List (ℕ×ℕ)
 | 0,_,_,y,_=>(y,[])
 | r+1,i,z,y,v=>
  let width:=if i<2 then 30 else k
  atom (z%(1 <<< width)) fun s=>
  atom (if i<2 then s else v+s-1224) fun d=>
  atom (y+d) fun a=>
  let tail:=dFD q t w n k r (i+1) (z >>> width) a d
  if r=0 then (a,[]) else
  let x:=t*((i+1)*q*w/(6*t*n)+1)-1
  (tail.1,(x,a) :: tail.2)
private def hDL:ℕ→ℕ→ List (ℕ×ℕ)
 | 0,_=>[]
 | n+1,z=>(z%524288,(z >>> 19)%4835703278458516698824704) :: hDL n (z >>> 101)
/-- The two envelope amounts are computed in Lean over all required
    orders. A separate bit retains every explicit bevel coupon. -/
def pG8(b u q t x:ℕ):Row:=
 let a:=x%4194304
 let w:=(x >>> 22)%2097152
 let l:=(x >>> 43)%4194304
 let e:=(x >>> 65)%32768
 let j:=(x >>> 80)%8388608
 let n:=(x >>> 103)%512+1
 let k:=(x >>> 112)%32
 let h:=(x >>> 117)%2
 let r:=(x >>> 118)%4
 let y:=x >>> 120
 let inc:=if r=3 then y%32768 else r
 let z:=if r=3 then y >>> 15 else y
 let m:=(e*(j+178276-131962)+j+131071*(a-b)+178275)/178276+inc
 let aav:=if h=0 then nhY.flat (hHP b u a w m e)
  else nhY.cuts (hDL (u+1) z)
 let v:=dFD q t w n k n 0 (z >>> (101*h*(u+1))) 0 0
 ⟨a,w,l,m,e,j,aav,⟨m7y b u a w v.1 q v.2,v.1,v.2⟩⟩
private theorem nfz (b u q t x : ℕ) :
    ExactEntry20 q b u (pG8 b u q t x) := by
  constructor
  · rfl
  · intro δ h
    dsimp only [pG8] at h ⊢
    split at h
    · exact nhY.flat.inj h
    · contradiction

theorem py9 {d mult top b u i j N : ℕ} (f : dFG) (ys : List ℕ)
    (h : f.dFW d mult top b u N=true)
    (hx : oneTally20 d mult top b u j f i (ys.map (pG8 b u top mult))=true) :
    Low d mult top b u N i j := by
  have he : ∀ r∈ys.map (pG8 b u top mult), ExactEntry20 top b u r := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    exact nfz b u top mult x
  rw [oneTally20_eq _ _ _ _ _ _ _ _ _ he,pG6] at hx
  exact aKV f _ h hx

end aaa.adI.bGf.py0
end
end
