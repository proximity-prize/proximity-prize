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
 else 430000-z ≤ 1000*s ∧
      548313628000000 + 2987000000*z < 1100000000*(m-s+1)

private def chain65 (cheap : Bool) (lo : ℤ) : Prop :=
 ∀ z : ℤ, lo ≤ z → z ≤ 72000 →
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
   430000-lo≤1000*s ∧ 548313628000000+2987000000*hi<1100000000*(m-s+1)) ∧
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
private theorem end65 {cheap : Bool} : chain65 cheap 72001 := by
 intro z a b
 omega

private theorem lowChain65 : chain65 true 0 := by
 refine step65 2097152 23884 330 423558 725000 3300000 2411 539453 256635 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2073267 57738 330 406631 725000 3132805 2708 609631 239258 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2039413 72000 330 399500 725000 2895827 8007 2085584 234773 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 exact end65

private theorem highChain65 : chain65 false 0 := by
 refine step65 2097152 7707 430 431646 519824 4300000 795 75414 266530 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2089444 13508 423 428746 535570 4176044 850 91093 263930 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2083643 18198 417 426401 548299 4075437 901 105654 261778 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2078953 22096 412 424452 558879 3992607 950 119537 259976 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2075055 25319 408 422840 567627 3925321 995 132246 258489 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2071832 27892 405 421554 574611 3872760 1034 143235 257319 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2069259 29800 403 420600 579790 3834749 1064 151716 256474 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2067351 31470 401 419765 584323 3801393 1092 159606 255693 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2065681 33068 399 418966 588660 3769703 1120 167492 254926 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2064083 34659 397 418170 592978 3738517 1149 175656 254155 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2062492 35790 396 417605 596049 3717380 1171 181799 253664 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2061361 36742 395 417129 598633 3699463 1189 186879 253225 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2060409 37628 394 416686 601038 3682799 1207 191912 252804 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2059523 38494 393 416253 603388 3666597 1225 196945 252388 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2058657 39361 392 415819 605741 3650535 1243 201993 251968 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2057790 40236 391 415382 608116 3634466 1261 207068 251544 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2056915 41122 390 414939 610521 3618341 1281 212636 251115 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2056029 42023 389 414488 612967 3602139 1301 218235 250677 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2055128 42940 388 414030 615456 3585832 1322 224104 250233 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2054211 43349 388 413825 616567 3579413 1331 226629 250097 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2053802 44060 387 413470 618496 3566550 1348 231369 249718 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2053091 44914 386 413043 620814 3551573 1369 237209 249289 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2052237 45302 386 412849 621868 3545595 1378 239733 249158 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2051849 46021 385 412489 623819 3532879 1396 244746 248771 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2051130 46900 384 412050 626205 3517846 1419 251120 248329 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2050251 47310 384 411845 627319 3511693 1429 253919 248188 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2049841 48059 383 411470 629351 3498823 1449 259465 247786 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2049092 48977 382 411011 631843 3483580 1473 266154 247324 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2048174 49417 382 410791 633038 3477154 1485 269476 247170 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2047734 50201 381 410399 635166 3464074 1507 275570 246751 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2046950 51164 380 409918 637780 3448586 1534 283060 246267 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2045987 52229 379 409385 640671 3431845 1565 291634 245743 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2044922 53361 378 408819 643744 3414390 1598 300785 245191 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2043790 54547 377 408226 646963 3396466 1634 310735 244616 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2042604 55781 376 407609 650313 3378164 1673 321487 244019 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2041370 57064 375 406968 653796 3359526 1714 332801 243399 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2040087 59051 373 405974 659190 3330545 1782 351467 242364 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2038100 61498 371 404751 665832 3296636 1869 375330 241141 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2035653 64312 369 403344 673472 3259507 1974 404078 239755 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2032839 68236 366 401382 684124 3209809 2134 447647 237757 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 refine step65 2028915 72000 362 399500 694341 3142341 2454 535652 235988 (by unfold check65 ScalarCheck66;decide +kernel) ?_
 exact end65

private theorem failedRate65 {D : KerD45Data} {loss : ℕ}
    (hl : loss ≤ 1441)
    (failed : ¬Graph47.Ledger.rate D 1 1 1 0 loss 330 0) :
    1100000000*((H D:ℤ)+4*((D.n0:ℤ)+D.n1)+↑(2*loss)-4006697) <
    548313628000000 + 2987000000*((D.n0:ℤ)+D.n1+D.n3) := by
 have hx : HeightSlack47 D 0=0 := by unfold HeightSlack47; omega
 unfold Graph47.Ledger.rate at failed
 simp only [hx,natDegree_one] at failed
 have hlow := D.hWF_lo
 norm_num [B6401Params.wY] at hlow
 unfold N47.H
 omega

private theorem jointBranch65 {D : KerD45Data} {loss : ℕ}
    (ex : D.n0+D.n1+D.n3 ≤ 72000) (cheap : Bool)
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
    (hl : loss ≤ 1441) (ex : D.n0+D.n1+D.n3 ≤ 72000)
    (diag : H D + 4*(D.n0+D.n1) ≤ 4720000)
    (pay : ∀ s : ℤ, 430000-((D.n0:ℤ)+D.n1+D.n3) ≤ 1000*s →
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
