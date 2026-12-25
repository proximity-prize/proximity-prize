import ProximityPrize.SubmissionBinaryLower.FourthColorCount48
set_option linter.all false

/- In the scalar projection an increase of H adds to the diagonal and
   reduces the rate at the same time. First test the low rate directly.
   On failure, eliminate H from the rate inequality and recover a smaller
   diagonal. The coordinates of order zero and three cost less than those
   of order one in this elimination. We bound all three by the latter. -/
/- Retain the off-diagonal correction in units of 1/10000 through the
   application of Sphere51.scale. Only the rate itself is integral. -/
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
section
set_option maxHeartbeats 350000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
open B6430Wall1R B6407NativePlace B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
attribute [local irreducible] Ndom
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
noncomputable section
variable (a:Graph47 D U P S r t u g ix loss)
variable {M:Finset L}
namespace Ledger
variable {C:Finset I} (b:Ledger U D P S r t u g ix C) (w:Ground M U D P S r t u g)
def quote66 (D:KerD45Data) (span:ℕ) (s:ℤ) (B:ℕ):Prop :=
 ∃ (N:ℕ),(targets D).card≤N ∧
 ∃ (l m e:ℤ) (h k p:ℝ),m≤725000∧s≤516∧2*l+(bad D:ℤ)≤871000 ∧
  (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+span+s≤ m+2*1479061+1048575 ∧
  s*10000≤e+7*(bad D:ℤ) ∧
  Sphere51.level B l ((e:ℝ)/10000) m h k p N
include a b w
theorem mass66 (ct:ChartNative47 D) (s:ℤ) (B:ℕ)
  (qt:quote66 D (3*(r.natDegree+t.natDegree+ix)+2*loss) s B)
  (fm:∀j∈U,1479061≤good D P S t j C+loss)
  (ok:rate D r t u ix loss s C.card) :
  U.card≤B+7251:=by
 obtain ⟨N,bound,l,m,e,h,k,p,ml,sl,dl,tl,el,lv⟩:=qt
 let V:=U.filter fun j=>good D P S t j C≤1480000
 let W:=U.filter fun j=>¬good D P S t j C≤1480000
 have split:V.card+W.card=U.card:=Finset.card_filter_add_card_filter_not ..
 have up (j:K) (hj:j∈U):gram (b.sites M) b.row j j≤ m*10000000000:=by
  have jp:=b.fee_bound a w ct ok fm j hj
  have js:1479061≤good D P S t j C+loss:=fm j hj
  have er:=(b.right w j hj).2
  have sd:=(a.base j hj).2.1
  unfold bill width at jp
  unfold heightH cover at er
  rw[gs]
  clear * - jp js er sd tl
  omega
 have edge:=b.side a w ct ok fm
 have hi:W.card≤7251:=by
  apply Quintic47.high W (b.sites M) b.row
  ·intro i hi
   exact le_trans (up i (Finset.mem_filter.mp hi).1) (by clear * - ml; omega)
  intro i hi j hj ne
  obtain ⟨im,ip⟩:=Finset.mem_filter.mp hi
  obtain ⟨jm,jp⟩:=Finset.mem_filter.mp hj
  exact (edge i im j jm ne).2 sl (not_le.mp ip) (not_le.mp jp)
 have lo:V.card≤B:=by
  apply Sphere51.scale V _ b.row _ (b.sub w) bound (l*10000000000) (e*1000000)
    (m*10000000000) B (a:=h) (b:=k) (p:=p)
  ·push_cast
   rw[show (e:ℝ)*1000000/10000000000=(e:ℝ)/10000 by ring]
   simpa only[mul_div_cancel_right₀ _ (by norm_num:(10000000000:ℝ)≠0)] using lv
  ·intro i hi
   exact le_trans (by clear * - dl; omega) (b.diag i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  ·exact fun i hi=>up i (Finset.mem_filter.mp hi).1
  intro i hi j hj ne
  exact le_trans (edge i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne).1 (by clear * - el; omega)
 omega
end Ledger
end
end Graph47
theorem scalarLayer66 (ct:ChartNative47 D) (cap:∀i,D.k i≤3)
  (U:Finset K) (P:K→ K[X]) (inj:Set.InjOn P U) (deg:∀y∈U,(P y).natDegree≤1048575)
  (graph:∀y∈U,D.f0.eval (P y)=D.f1.eval (P y)*(P y).derivative∧D.f1.eval (P y)≠0)
  (loss:ℕ) (C:Finset I) (loC:∀i∈C,D.k i=0)
  (fits:∀y∈U,1479061≤((fitsProjective47 D (P y) 1 1)\C).card+loss)
  (s:ℤ) (B:ℕ) (qt:Graph47.Ledger.quote66 D (2*loss) s B)
  (ok:Graph47.Ledger.rate D 1 1 1 0 loss s C.card) :
  U.card≤ B+7251:=by
 have a:=Graph47.scalar inj deg graph (loss:=loss) (fun y hy=>(fits y hy).trans (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _))
 obtain ⟨e⟩:=a.ledger ct cap (Graph47.ready_zero ct) C loC
 obtain ⟨M,w⟩:=Graph47.ground (U:=U) (D:=D) (P:=P) (S:=fun _=>1)
  (r:=1) (t:=1) (u:=1) (g:=1)
 exact e.mass66 a w ct s B (by simpa only [natDegree_one,zero_add,mul_zero] using qt)
  (by simpa only [Graph47.Ledger.good,one_mul] using fits) (by simpa only [natDegree_one] using ok)
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6407Table4Common N47 B6407NativePlace B6407NativePlace.Fourth47
open B6407NativePlace.Fourth47.Family47
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

private def band65 (cheap : Bool) (z s m : ℤ) : Prop :=
 if cheap then s = 330 ∧ m = 725000
 else ((if z≤7707 then 440000 else 430000):ℤ)-z ≤ 1000*s ∧
      549137628000000 + 2987000000*z < 1100000000*(m-s+1)

private def chain65 (cheap : Bool) (lo : ℤ) : Prop :=
 ∀ z : ℤ, lo ≤ z → z ≤ 75146 →
 ∃ (N : ℕ), 2097152 ≤ (N:ℤ)+z ∧ ∃ (s d m e : ℤ) (x y p : ℝ),
   m ≤ 725000 ∧ s ≤ 516 ∧ 2*d+z ≤ 871000 ∧
   10000*s ≤ e+7*z ∧ band65 cheap z s m ∧
   Sphere51.level 6599999999992749 d ((e:ℝ)/10000) m x y p N

open Sphere51 (level cap c1 c2 c3 c4)
private def ScalarCheck66 (N:ℕ) (d m e a b p:ℤ):Prop:=
 0<d∧0≤e∧0 ≤ m∧0≤a∧0 ≤ b∧(N+2:ℤ)*p≤3*d^2∧
 0≤2*a*10000-e∧0≤(a^2+2*b+p)*10000-2*a*e∧
 0≤2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e)∧
 0 ≤ b^2*10000-2*a*b*e+p*((a^2+2*b+p)*10000-2*a*e)∧
 (N:ℤ)*(m*(m^2+a*m+b)^2)*10000<6599999999992749*
   ((2*a*b*10000-e*(a^2+2*b)+p*(2*a*10000-e))*d^2-N*e*b^2)
private theorem scalarCheck66 (N:ℕ) (d m e a b p:ℤ) (h:ScalarCheck66 N d m e a b p):
 level 6599999999992749 d ((e:ℝ)/10000) m a b p N:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩:=h
 unfold level cap c1 c2 c3 c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast h0
 ·exact div_nonneg (by exact_mod_cast h1) (by norm_num)
 ·exact_mod_cast h2
 ·exact_mod_cast h3
 ·exact_mod_cast h4
 ·exact_mod_cast h5
 ·have hc:=Int.cast_nonneg (R:=ℝ) h6
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h7
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h8
  push_cast at hc
  linarith only[hc]
 ·have hc:=Int.cast_nonneg (R:=ℝ) h9
  push_cast at hc
  linarith only[hc]
 ·have hc:=(Int.cast_lt (R:=ℝ)).mpr h10
  push_cast at hc
  norm_num
  linarith only[hc]
private def check65 (cheap : Bool) (N : ℕ) (lo hi s d m e x y p : ℤ) : Prop :=
 2097152≤(N:ℤ)+lo ∧ m≤725000 ∧ s≤516 ∧ 2*d+hi≤871000 ∧
 10000*s≤e+7*lo ∧
 (if cheap then s=330 ∧ m=725000 else
   ((if lo≤7707 then 440000 else 430000):ℤ)-lo≤1000*s ∧ 549137628000000+2987000000*hi<1100000000*(m-s+1)) ∧
 ScalarCheck66 N d m e x y p
private theorem step65 {cheap : Bool} {lo : ℤ} (N : ℕ) (hi s d m e x y p : ℤ)
  (v : check65 cheap N lo hi s d m e x y p)
  (t : chain65 cheap (hi+1)) : chain65 cheap lo := by
 intro z hz zu
 by_cases h:z≤hi
 case neg => exact t z (by omega) zu
 obtain ⟨u0,u1,u2,u3,u4,bd,lv⟩:=v
 refine ⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,?_,scalarCheck66 N d m e x y p lv⟩
 · unfold band65
   split_ifs at bd ⊢ <;> omega
private theorem end65 {cheap : Bool} : chain65 cheap 75147 := by
 intro z a b
 omega

private theorem lowChain65 : chain65 true 0 := by
 refine step65 2097152 23884 330 423558 725000 3300000 2411 539453 256635 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2073267 57738 330 406631 725000 3132805 2708 609631 239258 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2039413 75146 330 397927 725000 2895827 7166 1843704 232928 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 exact end65

private theorem highChain65 : chain65 false 0 := by
 refine step65 2097152 3262 440 433869 508513 4400000 760 65281 269282 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2093889 5762 437 432619 515299 4347159 780 70995 268150 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2091389 7539 435 431730 520122 4309659 795 75282 267368 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2089612 9043 433 430978 524204 4277220 808 79029 266664 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2088108 14669 421 428165 539470 4146692 864 95134 263384 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2082482 18878 416 426061 550894 4057310 912 108769 261506 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2078273 22175 412 424412 559843 3987847 954 120669 260012 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2074976 25173 408 422913 567980 3924768 996 132547 258588 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2071978 27660 405 421670 574730 3873782 1034 143244 257443 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2069491 29534 403 420733 579817 3836373 1063 151471 256608 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2067617 31190 401 419905 584312 3803255 1091 159348 255830 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2065961 32782 399 419109 588633 3771663 1119 167227 255066 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2064369 33896 398 418552 591657 3750519 1139 172856 254584 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2063255 34826 397 418087 594181 3732721 1157 177877 254156 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2062325 35688 396 417656 596521 3716211 1173 182397 253747 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2061463 36529 395 417235 598803 3700177 1190 187140 253341 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2060622 37368 394 416816 601081 3684290 1206 191672 252936 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2059783 38214 393 416393 603377 3668417 1224 196683 252526 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2058937 39071 392 415964 605703 3652495 1242 201723 252109 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2058080 39941 391 415529 608064 3636496 1260 206793 251687 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2057210 40316 391 415342 609083 3630406 1268 209029 251567 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2056835 40988 390 415006 610907 3617781 1283 213222 251206 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2056163 41282 390 414859 611705 3613077 1289 214917 251110 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2055869 41926 389 414537 613453 3601019 1304 219094 250756 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2055225 42210 389 414395 614224 3596511 1310 220786 250663 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2054941 42856 388 414072 615977 3584523 1326 225213 250307 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2054295 43144 388 413928 616759 3580001 1332 226915 250211 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2054007 43800 387 413600 618539 3567985 1348 231365 249850 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2053351 44096 387 413452 619343 3563393 1355 233314 249751 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2053055 44763 386 413118 621153 3551321 1371 237791 249383 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2052388 45067 386 412966 621979 3546652 1378 239755 249281 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2052084 45747 385 412626 623824 3534524 1395 244493 248908 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2051404 46061 385 412469 624677 3529764 1403 246709 248801 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2051090 46754 384 412123 626558 3517566 1421 251712 248421 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2050397 47078 384 411961 627438 3512715 1429 253945 248310 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2050073 47786 383 411607 629359 3500447 1448 259213 247923 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2049365 48120 383 411440 630266 3495491 1456 261467 247807 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2049031 48843 382 411078 632228 3483153 1476 267002 247412 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2048308 49189 382 410905 633168 3478092 1485 269513 247291 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2047962 49928 381 410536 635174 3465670 1506 275321 246888 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2047223 50288 381 410356 636151 3460497 1515 277852 246761 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2046863 51045 380 409977 638206 3447977 1537 283933 246349 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2046106 52008 379 409496 640820 3432678 1565 291685 245862 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2045143 53090 378 408955 643757 3415937 1597 300540 245328 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2044061 54248 377 408376 646901 3398363 1632 310223 244763 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2042903 55467 376 407766 650210 3380257 1671 320956 244171 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2041684 56740 375 407130 653665 3361724 1711 332020 243555 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2040411 58066 374 406467 657265 3342813 1755 344135 242914 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2039085 60114 372 405443 662824 3313531 1827 363883 241849 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2037037 62646 370 404177 669698 3279195 1919 389107 240583 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2034505 65572 368 402714 677641 3241471 2033 420240 239141 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2031579 69660 365 400670 688739 3190989 2205 467018 237061 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2027491 75146 361 397927 703632 3122373 2507 548972 234298 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 exact end65

private theorem failedRate65 {D : KerD45Data} {loss : ℕ}
    (hl : loss ≤ 1521)
    (failed : ¬Graph47.Ledger.rate D 1 1 1 0 loss 330 0) :
    1100000000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*loss)-4006697) <
    549137628000000 + 2987000000*((D.n0:ℤ)+D.n1+D.n3) := by
 have hx : HeightSlack47 D 0=0 := by unfold HeightSlack47; omega
 unfold Graph47.Ledger.rate at failed
 simp only [hx,natDegree_one] at failed
 have hlow := D.hWF_lo
 norm_num [B6401Params.wY] at hlow
 unfold N47.H
 omega

private theorem jointBranch65 {D : KerD45Data} {loss : ℕ}
    (ex : D.n0+D.n1+D.n3 ≤ 75146) (cheap : Bool)
    (rate : ∀ s m : ℤ, band65 cheap ((D.n0:ℤ)+D.n1+D.n3) s m →
     (H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*loss)+s ≤ m+2*1479061+1048575 ∧
     Graph47.Ledger.rate D 1 1 1 0 loss s 0) :
    ∃ s : ℤ, Graph47.Ledger.quote66 D (2*loss) s 6599999999992749 ∧
      Graph47.Ledger.rate D 1 1 1 0 loss s 0 := by
 have chain : chain65 cheap 0 := by
   cases cheap
   · exact highChain65
   · exact lowChain65
 obtain ⟨N,hN,s,d,m,e,x,y,p,u1,u2,u3,u4,bd,lv⟩ :=
   chain ((D.n0:ℤ)+D.n1+D.n3) (by positivity) (by omega)
 have bound : (targets D).card ≤ N := by
   have u : (targets D).card ≤ (regular D).card := Finset.card_image_le
   have v := sumsR D
   clear * - hN u v
   omega
 obtain ⟨size,ok⟩ := rate s m bd
 unfold Graph47.Ledger.quote66 Graph47.Ledger.bad
 refine ⟨s,⟨N,bound,d,m,e,x,y,p,u1,u2,?_,size,?_,lv⟩,ok⟩
 · clear * - u3; omega
 · clear * - u4; omega

/-- The rate implication is needed only when the direct test at 330 fails. -/
theorem jointQuote65 {D : KerD45Data} {loss : ℕ}
    (hl : loss ≤ 1521) (ex : D.n0+D.n1+D.n3 ≤ 75146)
    (diag : H D + 4*(D.n0+D.n1) ≤ 4720000)
    (pay : ∀ s : ℤ, ((if ((D.n0:ℤ)+D.n1+D.n3)≤7707 then 440000 else 430000):ℤ)-((D.n0:ℤ)+D.n1+D.n3) ≤ 1000*s →
     Graph47.Ledger.rate D 1 1 1 0 loss s 0) :
    ∃ s : ℤ, Graph47.Ledger.quote66 D (2*loss) s 6599999999992749 ∧
      Graph47.Ledger.rate D 1 1 1 0 loss s 0 := by
 by_cases ok : Graph47.Ledger.rate D 1 1 1 0 loss 330 0
 · apply jointBranch65 ex true
   intro s m bd
   change s=330 ∧ m=725000 at bd
   obtain ⟨rfl,rfl⟩ := bd
   exact ⟨by clear * - diag hl; omega,ok⟩
 apply jointBranch65 ex false
 intro s m bd
 simp only [band65,Bool.false_eq_true,ite_false] at bd
 refine ⟨?_,pay s bd.1⟩
 have upper := failedRate65 hl ok
 clear * - upper bd
 omega
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
