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
private theorem endScalar65 {a:ℤ} {B:ℕ}:Covers54 a B 64078:=by
 intro z l u
 omega
private def checkScalar65 (N:ℕ) (a:ℤ) (B:ℕ) (lo hi s d m e x y p:ℤ):Bool :=
 let c4:=2*x-e
 let c3:=x^2+2*y-2*x*e+p
 let c2:=2*x*y-e*(x^2+2*y)+p*c4
 let c1:=y^2-2*x*y*e+p*c3
 decide (2097152≤(N:ℤ)+lo∧m≤725000∧s≤516∧2*d+hi≤871000 ∧
  501541000+2690*hi≤m*1000∧10000*s≤10000*e+7*lo ∧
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
 refine stepScalar65 2097152 7866 430 431567 522701 430 794 75179 266432 (by decide +kernel) ?_
 refine stepScalar65 2089285 13567 423 428716 538037 418 847 90286 263914 (by decide +kernel) ?_
 refine stepScalar65 2083584 18265 417 426367 550674 408 898 104783 261744 (by decide +kernel) ?_
 refine stepScalar65 2078886 22074 412 424463 560921 400 945 118082 259997 (by decide +kernel) ?_
 refine stepScalar65 2075077 25434 408 422783 569959 393 990 130853 258417 (by decide +kernel) ?_
 refine stepScalar65 2071717 27922 405 421539 576652 388 1026 141037 257315 (by decide +kernel) ?_
 refine stepScalar65 2069229 29926 403 420537 582042 384 1058 150013 256401 (by decide +kernel) ?_
 refine stepScalar65 2067225 31459 401 419770 586166 381 1083 157053 255714 (by decide +kernel) ?_
 refine stepScalar65 2065692 33446 399 418777 591511 377 1117 166644 254695 (by decide +kernel) ?_
 refine stepScalar65 2063705 35023 397 417988 595753 374 1145 174527 253980 (by decide +kernel) ?_
 refine stepScalar65 2062128 36592 395 417204 599974 371 1175 182921 253222 (by decide +kernel) ?_
 refine stepScalar65 2060559 37692 394 416654 602933 369 1196 188819 252747 (by decide +kernel) ?_
 refine stepScalar65 2059459 38767 393 416116 605825 367 1218 194957 252229 (by decide +kernel) ?_
 refine stepScalar65 2058384 39852 392 415574 608743 365 1240 201134 251704 (by decide +kernel) ?_
 refine stepScalar65 2057299 40443 391 415278 610333 364 1252 204499 251478 (by decide +kernel) ?_
 refine stepScalar65 2056708 41510 390 414745 613203 362 1275 210936 250905 (by decide +kernel) ?_
 refine stepScalar65 2055641 42629 389 414185 616214 360 1300 217905 250358 (by decide +kernel) ?_
 refine stepScalar65 2054522 43240 388 413880 617857 359 1313 221560 250126 (by decide +kernel) ?_
 refine stepScalar65 2053911 44346 387 413327 620832 357 1339 228796 249532 (by decide +kernel) ?_
 refine stepScalar65 2052805 45506 386 412747 623953 355 1367 236577 248966 (by decide +kernel) ?_
 refine stepScalar65 2051645 46142 385 412429 625663 354 1382 240761 248723 (by decide +kernel) ?_
 refine stepScalar65 2051009 47290 384 411855 628752 352 1411 248814 248108 (by decide +kernel) ?_
 refine stepScalar65 2049861 48498 383 411251 632001 350 1442 257421 247520 (by decide +kernel) ?_
 refine stepScalar65 2048653 49161 382 410919 633785 349 1458 261909 247266 (by decide +kernel) ?_
 refine stepScalar65 2047990 50358 381 410321 637005 347 1491 271029 246626 (by decide +kernel) ?_
 refine stepScalar65 2046793 51620 380 409690 640399 345 1526 280716 246012 (by decide +kernel) ?_
 refine stepScalar65 2045531 52910 379 409045 643869 343 1562 290700 245390 (by decide +kernel) ?_
 refine stepScalar65 2044241 54226 378 408387 647409 341 1601 301459 244755 (by decide +kernel) ?_
 refine stepScalar65 2042925 55568 376 407716 651019 339 1641 312517 244109 (by decide +kernel) ?_
 refine stepScalar65 2041583 56939 375 407030 654707 337 1684 324357 243448 (by decide +kernel) ?_
 refine stepScalar65 2040212 58339 374 406330 658473 335 1729 336744 242774 (by decide +kernel) ?_
 refine stepScalar65 2038812 60436 372 405282 664114 332 1800 356226 241689 (by decide +kernel) ?_
 refine stepScalar65 2036715 63360 370 403820 671980 328 1904 384705 240196 (by decide +kernel) ?_
 refine stepScalar65 2033791 64077 367 403461 673909 323 2123 446033 240114 (by decide +kernel) ?_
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
 have cap:g.WF≤5643250:=by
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
   1479061≤((fitsProjective47 d.D (P y) 1 1)\(∅:Finset I)).card+1281:=by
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
   have ha:1477780≤e.D.Az.card:=e.D.hAz_card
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
 have sig63:∀y∈V,1477780≤(fitsProjective47 d.D (P y) 1 1 \ (Finset.univ.filter fun i=>d.D.k i=0)).card+gapLoss63 d.D:=by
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
