import ProximityPrize.SubmissionBinaryLower.Line60
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPrMain47

/- The scalar projection needs the price with no erased coordinates.
   Certify a finer partition only for this case. All other layers can
   still use the original coupons. The interval check is specialized
   from Sphere54Tickets and the projection from Line60. -/
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
private theorem startScalar65 {a:ℤ} {B:ℕ} (lo:ℤ) (b:59000000000≤B)
  (h:lo=0∨1000*(lo-1)<4*a) (t:Covers54 a B lo):Ticket54 a B:=
 ⟨b,fun z zn za zu=>t z (by omega) zu⟩
private theorem endScalar65 {a:ℤ} {B:ℕ}:Covers54 a B 61484:=by
 intro z l u
 omega
private def checkScalar65 (N:ℕ) (a:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x-e
 let c3:=x^2+2*y-2*x*e+p
 let c2:=2*x*y-e*(x^2+2*y)+p*c4
 let c1:=y^2-2*x*y*e+p*c3
 decide (2097152≤(N:ℤ)+lo∧m≤725000∧s≤516∧2*d+hi≤871000 ∧
  501371000+2690*hi≤m*1000∧10000*s≤10000*e+7*lo ∧
  430000-a-lo≤1000*s ∧
  0<d∧0≤e∧0≤m∧0≤x∧0≤y∧((N:ℤ)+2)*p≤3*d^2 ∧
  0≤c4∧0≤c3∧0≤c2∧0≤c1 ∧
  (N:ℤ)*(m*(m^2+x*m+y)^2)<((B-7251:ℕ):ℤ)*(c2*d^2-(N:ℤ)*e*y^2))
private theorem stepScalar65 {a:ℤ} {B:ℕ} {lo:ℤ} (N:ℕ) (hi s d m e x y p:ℤ)
  (v:checkScalar65 N a B lo hi s d m e x y p=true) (t:Covers54 a B (hi+1)):Covers54 a B lo:=by
 intro z hz zu
 by_cases h:z≤hi
 case neg=>exact t z (by omega) zu
 simp only[checkScalar65,decide_eq_true_eq] at v
 obtain ⟨u0,u1,u2,u3,u4,u5,u6,dt,en,mn,xn,yn,pp,c4,c3,c2,c1,top⟩:=v
 refine ⟨N,by omega,s,d,m,e,x,y,p,u1,u2,by omega,by omega,by omega,by omega,?_⟩
 unfold Sphere51.level Sphere51.cap Sphere51.c1 Sphere51.c2 Sphere51.c3 Sphere51.c4
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact_mod_cast dt
 ·exact_mod_cast en
 ·exact_mod_cast mn
 ·exact_mod_cast xn
 ·exact_mod_cast yn
 ·exact_mod_cast pp
 ·exact_mod_cast c4
 ·exact_mod_cast c3
 ·exact_mod_cast c2
 ·exact_mod_cast c1
 ·exact_mod_cast top
private theorem scalarTicket65 : Ticket54 0 6800000000000000 := by
 refine startScalar65 0 (by decide) (by decide) ?_
 refine stepScalar65 2097152 7906 430 431547 522639 430 794 75172 266407 (by decide +kernel) ?_
 refine stepScalar65 2089245 13610 423 428695 537982 418 847 90279 263893 (by decide +kernel) ?_
 refine stepScalar65 2083541 18308 417 426346 550620 408 898 104775 261723 (by decide +kernel) ?_
 refine stepScalar65 2078843 22118 412 424441 560869 400 944 117856 259976 (by decide +kernel) ?_
 refine stepScalar65 2075033 25478 408 422761 569907 393 990 130842 258395 (by decide +kernel) ?_
 refine stepScalar65 2071673 27966 405 421517 576600 388 1026 141026 257294 (by decide +kernel) ?_
 refine stepScalar65 2069185 29969 403 420515 581988 384 1057 149778 256380 (by decide +kernel) ?_
 refine stepScalar65 2067182 31502 401 419749 586112 381 1082 156817 255694 (by decide +kernel) ?_
 refine stepScalar65 2065649 33488 399 418756 591454 377 1117 166631 254675 (by decide +kernel) ?_
 refine stepScalar65 2063663 35066 397 417967 595699 374 1145 174513 253960 (by decide +kernel) ?_
 refine stepScalar65 2062085 36634 395 417183 599917 371 1175 182906 253202 (by decide +kernel) ?_
 refine stepScalar65 2060517 37734 394 416633 602876 369 1196 188804 252727 (by decide +kernel) ?_
 refine stepScalar65 2059417 38809 393 416095 605768 367 1217 194712 252209 (by decide +kernel) ?_
 refine stepScalar65 2058342 39894 392 415553 608686 365 1240 201118 251684 (by decide +kernel) ?_
 refine stepScalar65 2057257 40485 391 415257 610276 364 1252 204483 251458 (by decide +kernel) ?_
 refine stepScalar65 2056666 41552 390 414724 613146 362 1275 210919 250885 (by decide +kernel) ?_
 refine stepScalar65 2055599 42671 389 414164 616156 360 1300 217887 250338 (by decide +kernel) ?_
 refine stepScalar65 2054480 43282 388 413859 617800 359 1313 221542 250105 (by decide +kernel) ?_
 refine stepScalar65 2053869 44387 387 413306 620773 357 1339 228778 249512 (by decide +kernel) ?_
 refine stepScalar65 2052764 45547 386 412726 623893 355 1367 236557 248946 (by decide +kernel) ?_
 refine stepScalar65 2051604 46182 385 412409 625601 354 1382 240742 248704 (by decide +kernel) ?_
 refine stepScalar65 2050969 47330 384 411835 628689 352 1410 248559 248089 (by decide +kernel) ?_
 refine stepScalar65 2049821 48538 383 411231 631939 350 1441 257165 247500 (by decide +kernel) ?_
 refine stepScalar65 2048613 49202 382 410899 633725 349 1458 261888 247247 (by decide +kernel) ?_
 refine stepScalar65 2047949 50399 381 410300 636945 347 1490 270770 246606 (by decide +kernel) ?_
 refine stepScalar65 2046752 51661 380 409669 640340 345 1525 280455 245992 (by decide +kernel) ?_
 refine stepScalar65 2045490 52950 379 409025 643807 343 1562 290678 245370 (by decide +kernel) ?_
 refine stepScalar65 2044201 54266 378 408367 647347 341 1600 301196 244736 (by decide +kernel) ?_
 refine stepScalar65 2042885 55608 376 407696 650957 339 1641 312493 244089 (by decide +kernel) ?_
 refine stepScalar65 2041543 56978 375 407011 654642 337 1683 324092 243430 (by decide +kernel) ?_
 refine stepScalar65 2040173 58378 374 406311 658408 335 1728 336478 242756 (by decide +kernel) ?_
 refine stepScalar65 2038773 60474 372 405263 664047 332 1799 355956 241671 (by decide +kernel) ?_
 refine stepScalar65 2036677 61483 370 404758 666761 328 1939 395085 241317 (by decide +kernel) ?_
 exact endScalar65

open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open B6407NativeLabelAssembly B6407NativePlace B6407NativePlace.Fourth47
open B6401QuotInterp B6402HardFactor B6407GradedShear
open N47
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
variable {D:KerD45Data}
set_option maxHeartbeats 2000000
open Family47
open B6401FactorBound (G_val)
open B6407NativePlace in
def ScalarLaw65:Prop:=
 ∀ {u:I→ K} (f:Model u (fun _=>0) 1) (U:Finset K) (P:K→ K[X]) (Az:K→ Finset I),
  5242874≤f.WF → (∀z y,evalZContact f.F z=evalZContact f.F y) → 21000000000<U.card →
  (∀z∈U,G_val f.WF f.k (Az z)<72501) →
  (∀z∈U,∃d:NativeAt f z (P z) (Az z),∃s:KerD45Syzygy d.D,
   (∀i,d.D.k i≤3)∧(GTame47 s∨AbInput47 s)) →
  (U.image P).card<6800000000000001
theorem scalar65 (gprice:UnitPriceG60):ScalarLaw65:=by
 intro u g U P Az low same many gap63 live
 have cap:g.WF≤5641700:=by
  obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<U.card)
  obtain ⟨d,s,_,t⟩:=live j hj
  have ar:Area d.D:=by
   rcases t with t|t
   ·exact Area.g47 t.1 t.2
   exact Area.ab47 t
  have ht:=ar.cap
  unfold N47.H at ht
  rw[d.weight] at ht
  omega
 obtain ⟨A,b,c⟩:=N47.clean47 g low cap
 obtain ⟨z,hz,cz⟩:∃z∈U,z∉A:=by
  by_contra! h
  have:=Finset.card_le_card (show U⊆A from fun z hz=>h z hz)
  omega
 obtain ⟨d,s,ds,side⟩:=live z hz
 have ct:=N47.chart47 d (c z cz)
 have each (y:K) (hy:y∈U):
   (P y).natDegree≤1048575 ∧
   (d.D.f0.eval (P y)=d.D.f1.eval (P y)*(P y).derivative∧d.D.f1.eval (P y)≠0) ∧
   1479061≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+1201:=by
  obtain ⟨e,_,_⟩:=live y hy
  rw[←e.message]
  have hh:d.D.F=e.D.F:=d.contact.trans ((same z y).trans e.contact.symm)
  refine ⟨e.D.hPdeg,?_,?_⟩
  ·have h0:d.D.f0=e.D.f0:=by
    unfold KerD45Data.f0
    rw[hh]
   have h1:d.D.f1=e.D.f1:=by
    unfold KerD45Data.f1
    rw[hh]
   rw[h0,h1]
   refine ⟨?_,e.D.f1_eval_P_ne_zero⟩
   have h:=Projective47.at_real47 e.D
   rw[mul_comm]
   exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  ·have sub:e.D.Az⊆fitsProjective47 d.D e.D.P 1 1:=by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
     rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
   rw[Finset.sdiff_empty]
   have ha:1477860≤e.D.Az.card:=e.D.hAz_card
   have:=Finset.card_le_card sub
   omega
 let T:=U.image P
 choose! r hr he using show ∀Q∈T,∃y∈U,P y=Q from fun Q h=>Finset.mem_image.mp h
 let V:=T.image r
 have sub:V⊆U:=by
  intro y hy
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hy
  exact hr Q hQ
 have inj:Set.InjOn P V:=by
  intro x hx y hy e
  obtain ⟨Q,hQ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨R,hR,rfl⟩:=Finset.mem_image.mp hy
  rw[he Q hQ,he R hR] at e
  exact congrArg r e
 have sur:T⊆V.image P:=fun Q hQ=>Finset.mem_image.mpr ⟨r Q,Finset.mem_image_of_mem _ hQ,he Q hQ⟩
 have sig63:∀y∈V,1477860≤(fitsProjective47 d.D (P y) 1 1 \ (Finset.univ.filter fun i=>d.D.k i=0)).card+gapLoss63 d.D:=by
  intro y hy
  obtain ⟨e,_,_⟩:=live y (sub hy)
  refine gapSignal63 d.D (Az y) _ ?_ ?_ ?_
  ·rw[←e.fitSet];exact e.D.hAz_card
  ·rw[d.weight,d.orders];exact gap63 y (sub hy)
  intro i hi _
  rw[←e.message]
  rw[←e.fitSet] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by
    rw[e.D.hagree i hi,e.received,d.received,eval_one,mul_one,mul_zero,mul_zero]⟩
 have bnd:=layered51 gprice ct ds ⟨s,side⟩ V P inj (fun y h=>(each y (sub h)).1)
  (fun y h=>(each y (sub h)).2.1) 0 ∅ (by simp) (fun y h=>(each y (sub h)).2.2)
  sig63 (by simp) _ ⟨_,scalarTicket65,by simp[Credit54]⟩
 exact ((Finset.card_le_card sur).trans Finset.card_image_le).trans_lt (bnd.trans_lt (by decide))
theorem scalarLawBound65 : ScalarLaw65 :=
 scalar65 B6407NativePlace.Fourth47.Family47.LinearJet.Pencil.priceG60
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
