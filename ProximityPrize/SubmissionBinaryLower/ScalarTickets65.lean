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
private theorem endScalar65 {a:ℤ} {B:ℕ}:Covers54 a B 68769:=by
 intro z l u
 omega
private def checkScalar65 (N:ℕ) (a:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x-e
 let c3:=x^2+2*y-2*x*e+p
 let c2:=2*x*y-e*(x^2+2*y)+p*c4
 let c1:=y^2-2*x*y*e+p*c3
 decide (2097152≤(N:ℤ)+lo∧m≤725000∧s≤516∧2*d+hi≤871000 ∧
  502350000+2690*hi≤m*1000∧10000*s≤10000*e+7*lo ∧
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
 refine stepScalar65 2097152 7673 430 431663 522991 430 795 75420 266551 (by decide +kernel) ?_
 refine stepScalar65 2089478 13360 423 428820 538289 418 848 90532 264017 (by decide +kernel) ?_
 refine stepScalar65 2083791 18057 417 426471 550924 408 899 105038 261845 (by decide +kernel) ?_
 refine stepScalar65 2079094 21867 412 424566 561173 400 946 118345 260098 (by decide +kernel) ?_
 refine stepScalar65 2075284 24785 409 423107 569022 394 985 129394 258787 (by decide +kernel) ?_
 refine stepScalar65 2072366 27233 406 421883 575607 389 1021 139536 257654 (by decide +kernel) ?_
 refine stepScalar65 2069918 29685 403 420657 582203 384 1059 150271 256462 (by decide +kernel) ?_
 refine stepScalar65 2067466 31252 401 419874 586418 381 1084 157337 255811 (by decide +kernel) ?_
 refine stepScalar65 2065899 32771 399 419114 590504 378 1111 164880 255079 (by decide +kernel) ?_
 refine stepScalar65 2064380 33831 398 418584 593356 376 1129 169974 254622 (by decide +kernel) ?_
 refine stepScalar65 2063320 34866 397 418067 596140 374 1148 175305 254124 (by decide +kernel) ?_
 refine stepScalar65 2062285 35908 396 417546 598943 372 1168 180896 253618 (by decide +kernel) ?_
 refine stepScalar65 2061243 36962 395 417019 601778 370 1188 186524 253106 (by decide +kernel) ?_
 refine stepScalar65 2060189 37535 394 416732 603320 369 1199 189609 252887 (by decide +kernel) ?_
 refine stepScalar65 2059616 38570 393 416215 606104 367 1220 195493 252330 (by decide +kernel) ?_
 refine stepScalar65 2058581 39150 392 415925 607664 366 1232 198838 252105 (by decide +kernel) ?_
 refine stepScalar65 2058001 40204 391 415398 610499 364 1254 205008 251538 (by decide +kernel) ?_
 refine stepScalar65 2056947 41308 390 414846 613469 362 1278 211708 250998 (by decide +kernel) ?_
 refine stepScalar65 2055843 41912 389 414544 615094 361 1291 215341 250768 (by decide +kernel) ?_
 refine stepScalar65 2055239 42479 389 414260 616619 360 1304 218954 250498 (by decide +kernel) ?_
 refine stepScalar65 2054672 43046 388 413977 618144 359 1316 222345 250225 (by decide +kernel) ?_
 refine stepScalar65 2054105 44149 387 413425 621111 357 1342 229583 249627 (by decide +kernel) ?_
 refine stepScalar65 2053002 44772 386 413114 622787 356 1357 233741 249385 (by decide +kernel) ?_
 refine stepScalar65 2052379 45360 386 412820 624369 355 1371 237645 249106 (by decide +kernel) ?_
 refine stepScalar65 2051791 45950 385 412525 625956 354 1385 241559 248821 (by decide +kernel) ?_
 refine stepScalar65 2051201 46544 385 412228 627554 353 1400 245719 248535 (by decide +kernel) ?_
 refine stepScalar65 2050607 47144 384 411928 629168 352 1415 249891 248245 (by decide +kernel) ?_
 refine stepScalar65 2050007 48308 383 411346 632299 350 1445 258229 247616 (by decide +kernel) ?_
 refine stepScalar65 2048843 48968 382 411016 634074 349 1462 262953 247360 (by decide +kernel) ?_
 refine stepScalar65 2048183 49592 382 410704 635753 348 1479 267653 247064 (by decide +kernel) ?_
 refine stepScalar65 2047559 50218 381 410391 637437 347 1496 272364 246763 (by decide +kernel) ?_
 refine stepScalar65 2046933 51434 380 409783 640708 345 1530 281776 246107 (by decide +kernel) ?_
 refine stepScalar65 2045717 52720 379 409140 644167 343 1567 292002 245481 (by decide +kernel) ?_
 refine stepScalar65 2044431 53430 378 408785 646077 342 1587 297551 245210 (by decide +kernel) ?_
 refine stepScalar65 2043721 54710 377 408145 649520 340 1625 308057 244527 (by decide +kernel) ?_
 refine stepScalar65 2042441 56062 376 407469 653157 338 1667 319630 243871 (by decide +kernel) ?_
 refine stepScalar65 2041089 58094 374 406453 658623 335 1733 337770 242817 (by decide +kernel) ?_
 refine stepScalar65 2039057 60247 372 405376 664415 332 1805 357562 241772 (by decide +kernel) ?_
 refine stepScalar65 2036904 63179 370 403910 672302 328 1911 386550 240281 (by decide +kernel) ?_
 refine stepScalar65 2033972 67060 367 401970 682742 323 2061 427454 238321 (by decide +kernel) ?_
 refine stepScalar65 2030091 68768 363 401116 687336 317 2366 512280 237763 (by decide +kernel) ?_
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
 have cap:g.WF≤5645500:=by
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
   1479061≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+1361:=by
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
   have ha:1477700≤e.D.Az.card:=e.D.hAz_card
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
 have sig63:∀y∈V,1477700≤(fitsProjective47 d.D (P y) 1 1 \ (Finset.univ.filter fun i=>d.D.k i=0)).card+gapLoss63 d.D:=by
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
