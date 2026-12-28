import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw ufC
def kYx (z y m d:ℤ):Prop:=
 (y<=7000\/13568<=y\/11*m<=20480+3*y\/
 (4*z+8192<=y/\4096<=d)\/(4*z+4096<=y/\y<=8448)\/
 (4*z+4096<=y/\y<=8960/\15*m<=61439+y/\1024<=d)\/
 (4*z+4096<=y/\9216<=y/\15*m<=61439+y/\1024<=d)\/
 (4*z+4096<=y/\9472<=y/\15*m<=61439+y)\/
 (4*z+4096<=y/\10240<=y/\13*m<=53247+y))/\
 (y<=6272\/16384<=y\/1408*m<=2097152+395*y\/(4*z+4096<=y/\4096<=d))
theorem kYA (f:ℕ->ℤ) (y z:ℤ) (nn:0<=y-4*z)
 (cap:∀i,f i<=8*z+(y-4*z)):
 ∃d:ℤ,0<=d/\0<=y-4*z-d/\(∀i,f i<=8*z+(y-4*z-d))/\
 (∀k:ℤ,k=1024\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 by_cases a:4*z+4096<=y/\ ∀i,f i<=8*z+(y-4*z-4096)
 ·exact ⟨4096,by decide,by omega,a.2,by intros;omega⟩
 by_cases b:4*z+1024<=y/\ ∀i,f i<=8*z+(y-4*z-1024)
 ·refine ⟨1024,by decide,by omega,b.2,?_⟩
  rintro k (rfl|rfl) low ok
  ·exact le_rfl
  ·exact False.elim (a ⟨low,ok⟩)
 refine ⟨0,by decide,by omega,by simpa using cap,?_⟩
 rintro k (rfl|rfl) low ok
 ·exact False.elim (b ⟨low,ok⟩)
 ·exact False.elim (a ⟨low,ok⟩)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem kYz (η:BF64 →+* F) (f:Frame S 128 16384 (linear η high5) (linear η low5) p)
 (z y m d:ℤ) (ze:z=32*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=4096->4*z+k<=y→
   (∀i,128*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 y<=19072\/26112<=y\/10*m<=37500+3*y\/((y-4*z<=8192\/16384<=y-4*z)/\4096<=d):=by
 have tt:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have hd:(linear η high5).natDegree=16384:=udv η high5 14 uhw.1 uhw.2
 by_cases sm:y<=19072
 ·left;omega
 by_cases lg:26112<=y
 ·right;left;omega
 right;right
 have tight (ht:Cut S ((37500+3*S.U.natDegree)/10)):10*m<=37500+3*y:=by
  have:=bound _ ht
  omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·left;apply tight
  have rk:∀b c:F,b≠0->Test 128 (shape (linear η high5) (linear η low5) b c):=by
   intro b c n
   simpa only [km7,map_one,map_zero,one_mul,zero_mul,add_zero] using
    km9 η 1 0 0 0 (Or.inl one_ne_zero) b c n
  exact kZh f hd le rk (10*S.e.natDegree) 10 (by omega) (by decide) (by decide) (by omega) (by omega)
 obtain ⟨Q,rem,div,rd,nd⟩:=kmb S.e p f.en lt
 let k:=Q.natDegree
 have pd:p.natDegree=S.e.natDegree+k:=nd
 by_cases gg:¬8∣k
 ·left;apply tight
  obtain ⟨c,u,v,w,ne,top⟩:=kmk Q (linear η high5) (by omega) gg
  apply km8 f hd Q rem div rd (by omega) _ (10*p.natDegree) 10
    (by omega) (by decide) (by decide) (by omega) (by omega)
  rw[top]
  exact km9 η c u v w ne
 by_cases many:64∣k
 ·have g:Q.natDegree=64\/Q.natDegree=128\/Q.natDegree=192:=by change k=64\/k=128\/k=192;omega
  by_cases low:(klC Q).natDegree+32<=Q.natDegree
  ·right;refine ⟨by omega,reb 4096 (Or.inr rfl) (by omega) ?_⟩
   intro i
   have hz:(linear η high5).coeff 0=0:=by
    by_contra ne
    obtain ⟨j,hj⟩:=usv η high5 0 ne
    exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
   have hh:=kmm f (ueW η high5) hz Q rem div rd i
   omega
  left;apply tight
  obtain ⟨c,u,v,w,ne,top⟩:=kmj Q (linear η high5) (by omega) g (by omega)
  apply km8 f hd Q rem div rd (by omega) _ (10*p.natDegree) 10
    (by omega) (by decide) (by decide) (by omega) (by omega)
  rw[top]
  exact kmo η c u v w ne
 left
 apply tight
 obtain ⟨u,v⟩:=kml f hd k 203 pd (by omega) (by omega)
 by_cases g:¬16∣k
 ·exact kxY u v 9 15 1023 57 _ 4 (k/8) rfl (by omega) (by use k/16;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g':¬32∣k
 ·exact kxY u v 8 7 2047 40 _ 3 (k/16) rfl (by omega) (by use k/32;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 exact kxY u v 11 3 4095 31 _ 2 (k/32) rfl (by omega) (by use k/64;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem jim (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=4096->4*z+k<=y→
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 y<=6272\/16384<=y\/1408*m<=2097152+395*y\/(4*z+4096<=y/\4096<=d):=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 by_cases sm:y<=6272
 ·left;omega
 by_cases lg:16384<=y
 ·right;left;omega
 right;right
 have tight (ht:Cut S ((2097152+395*S.U.natDegree)/1408)):1408*m<=2097152+395*y:=by
  have:=bound _ ht
  omega
 by_cases big:4*z+4096<=y
 ·obtain ⟨Q,rem,div,rd,nd⟩:=kmb S.e p f.en (by omega)
  by_cases low:(klC Q).natDegree+16<=Q.natDegree
  ·right;refine ⟨big,reb 4096 (Or.inr rfl) big ?_⟩
   intro i
   have hz:(linear η high6).coeff 0=0:=by
    by_contra ne
    obtain ⟨j,hj⟩:=usv η high6 0 ne
    exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
   have hh:=kmm f (ueW η high6) hz Q rem div rd i
   omega
  left
  apply tight
  obtain ⟨c,u,v,w,ne,top⟩:=kmg Q (linear η high6) (by omega) (by omega)
  apply km8 f hd Q rem div rd (by omega) _ (22*p.natDegree) 11
    (by omega) (by decide) (by decide) (by omega) (by omega)
  rw[top]
  exact kmn η c u v w ne
 left
 apply tight
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·exact kZh f hd le (rank72 η) (22*S.e.natDegree) 11 (by omega) (by decide) (by decide) (by omega) (by omega)
 obtain ⟨k,pd⟩:=Nat.exists_eq_add_of_le lt.le
 obtain ⟨u,v⟩:=kxZ f hd k 63 pd (by omega) (by omega)
 by_cases g:¬2∣k
 ·exact kxY u v 12 31 255 105 _ 5 k rfl (by omega) (by use k/2;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g':¬4∣k
 ·exact kxY u v 13 15 511 86 _ 4 (k/2) rfl (by omega) (by use k/4;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 by_cases g'':¬8∣k
 ·exact kxY u v 13 7 1023 62 _ 3 (k/4) rfl (by omega) (by use k/8;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
 exact kxY u v 9 3 2047 31 _ 2 (k/8) rfl (by omega) (by use k/16;omega) (by decide)
   (by decide) (by rw[f.len];decide) (by omega) (by decide)
theorem kYB (η:BF64 →+* F) (f:Frame S 256 8192 (linear η high6) (linear η low6) p)
 (z y m d:ℤ) (ze:z=64*S.e.natDegree) (ye:y=S.U.natDegree)
 (bound:∀M:ℕ,Cut S M->m<=(M:ℤ))
 (reb:∀k:ℤ,k=1024\/k=4096->4*z+k<=y→
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 kYx z y m d:=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top
 have hd:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2
 have ld:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2
 have sp:=ueW η high6
 have hz:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain ⟨j,hj⟩:=usv η high6 0 ne
  exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 refine ⟨?_,jim η f z y m d ze ye bound reb⟩
 by_cases yu:y<=7000
 ·left;assumption
 right
 by_cases yl:13568<=y
 ·left;assumption
 right
 have narrow (ht:Cut S ((20480+3*S.U.natDegree)/11)):11*m<=20480+3*y:=by
  have:=bound _ ht
  omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 ·left
  exact narrow (kZh f hd le (rank72 η) 1166 11 (by omega) (by decide) (by decide) (by omega) (by omega))
 obtain ⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 by_cases ne:¬16∣s
 ·exact Or.inl (narrow (uAi8 f hd s pd (by omega) (by omega) ne (by omega)))
 by_cases eq:s=32
 ·subst s
  obtain ⟨a,tail⟩:=K6y f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  ·refine Or.inr (Or.inl ⟨by omega,reb 4096 (Or.inr rfl) (by omega) ?_⟩)
   intro i
   have hh:=kmq f sp hz (Or.inr rfl) (by decide) lo i
   omega
  exact .inl (narrow (k_B f hd sp ld pd (by omega) tail hi))
 have cases: s=16\/s=48:=by omega
 by_cases far:40<=p.natDegree
 ·have hh:=bound _ (k_A f hd s pd cases (by omega))
  exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))))
 have t:=bound _ (k_y f hd s pd cases (by omega))
 have e:s=16:=by omega
 subst s
 by_cases high:37<=p.natDegree
 ·exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))))
 by_cases early:p.natDegree<=33
 ·exact .inr (.inr (.inl ⟨by omega,by omega⟩))
 obtain ⟨a,tail⟩:=K6y f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+12)
 ·have drop:1024<=d:=by
   refine reb 1024 (Or.inl rfl) (by omega) ?_
   intro i
   have hh:=kmq f sp hz (Or.inl rfl) (by decide) lo i
   omega
  right;right;right
  obtain small|big:=le_or_gt p.natDegree 35
  ·exact .inl ⟨by omega,by omega,by omega,drop⟩
  exact .inr (.inl ⟨by omega,by omega,by omega,drop⟩)
 exact .inl (narrow (k_z f hd sp ld pd (by omega) tail hi))
end ProximityPrize.SubmissionBinaryLower.ucG.umB
