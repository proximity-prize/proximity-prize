import ProximityPrize.SubmissionBinaryLower.ProbeHasse72
set_option Elab.async false
set_option linter.all false
section _Merged_ProbePass72
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ucw ufC
section
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {h l p:F[X]}
lemma pr32_75 {a:F}(f:Frame S 256 8192 h l p)(c:h.natDegree=8192)(sp:Sparse h)(i:l.natDegree=128)(j:p.natDegree=S.e.natDegree+32)(d:p.natDegree<=63)(k:(p+C a*(Polynomial.X^32*S.e)).natDegree<p.natDegree)(o:S.e.natDegree+16<(p+C a*(Polynomial.X^32*S.e)).natDegree):
 Cut S ((37*S.U.natDegree+1000)/100):=by
 obtain ⟨_,u⟩:=axes72 f c 32 63 j (by decide) d
 have q:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top;obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^32*S.e)).natDegree by omega)
 have v:Axis S 1 256 63 (256*S.e.natDegree) (256*r):=
   uArP (b:=0) f c sp i (by decide) (Or.inl rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 .exact rect72 u v 75 15 255 256 _ 5 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases n:¬4∣r
 .exact rect72 u v 75 15 511 256 _ 4 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases m:¬8∣r
 .exact rect72 u v 75 7 1023 256 _ 3 (r/4) rfl (by omega) (by use r/8;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 exact rect72 u v 75 3 2047 256 _ 2 3 rfl (by omega) (by decide) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
lemma pr16_75 {a:F}(f:Frame S 256 8192 h l p)(c:h.natDegree=8192)(sp:Sparse h)(i:l.natDegree=128)(j:p.natDegree=S.e.natDegree+16)(d:p.natDegree<=63)(k:(p+C a*(Polynomial.X^16*S.e)).natDegree<p.natDegree)(n:S.e.natDegree+8<(p+C a*(Polynomial.X^16*S.e)).natDegree)(o:(p+C a*(Polynomial.X^16*S.e)).natDegree≠S.e.natDegree+12):
 Cut S ((37*S.U.natDegree+1000)/100):=by
 obtain ⟨_,u⟩:=axes72 f c 16 63 j (by decide) d
 have q:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top;obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le (show S.e.natDegree<=(p+C a*(Polynomial.X^16*S.e)).natDegree by omega)
 have v:Axis S 1 512 63 (512*S.e.natDegree) (512*r):=
   uArP (b:=1) f c sp i (by decide) (Or.inr rfl) _ _ (by omega) hr (by norm_num;omega)
 by_cases g:¬2∣r
 .exact rect72 u v 75 7 511 256 _ 3 r rfl (by omega) (by use r/2;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
 by_cases m:4∣r
 .omega
 exact rect72 u v 75 3 1023 256 _ 2 (r/2) rfl (by omega) (by use r/4;omega) (by decide)
    (by decide) (by rw[f.len]) (by omega) (by decide)
end
def Cases75 (z y m d:ℤ):Prop:=
 y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
lemma pass75 (η:BF64 →+* F)(f:Frame S 256 8192 (linear η high6) (linear η low6) p)(z y m d:ℤ)(ze:z=64*S.e.natDegree)(ye:y=S.U.natDegree)(bound:∀M:ℕ,Cut S M→m<=(M:ℤ))(r:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 Cases75 z y m d:=by
 have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top;have l:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2;have q:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2;have sp:=ueW η high6
 have t:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain ⟨j,hj⟩:=usv η high6 0 ne;exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold Cases75
 by_cases yu:y<=5376
 .left;assumption
 right
 by_cases yl:16384<=y
 .left;assumption
 right
 have w (h:Cut S ((37*S.U.natDegree+1000)/100)): (y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y):=by
  have g:=bound _ h;omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 .by_cases n:y<=9344
  .obtain ⟨a,b⟩:=f.u4e l (by decide) 36 (by omega)
   have hn:(linear η high6)≠0:=by intro x;rw[x,natDegree_zero] at l;omega
   have u:Axis S 1 0 36 0 8192:=⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨_,hn,l,b⟩⟩;have v:Axis S 0 256 0 (256*S.e.natDegree) 128:=(f.axes rfl (c:=72) (by omega) (by omega)).2
   have g:=bound _ (rect72 u v 9 63 127 181 ((4*S.U.natDegree+1500)/10) 6 1 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨n,by omega⟩
  have g:=bound _ (smallLayer f l le (rank72 η) 1386 11 (B:=(17770+3*S.U.natDegree)/11) (by omega) (by decide) (by decide) (by omega) (by omega))
  exact .inr (.inl ⟨by omega,by omega⟩)
 obtain ⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le;have deg:S.U.natDegree=256*p.natDegree:=by omega
 by_cases ne:¬16∣s
 .by_cases n:y<=9344
  .obtain ⟨u,v⟩:=axes72 f l s 36 pd (by omega) (by omega)
   by_cases aa:¬2∣s
   .have g:=bound _ (rect72 u v 10 31 255 146 ((4*S.U.natDegree+1500)/10) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨n,by omega⟩
   by_cases ab:¬4∣s
   .have g:=bound _ (rect72 u v 10 15 511 103 ((4*S.U.natDegree+1500)/10) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨n,by omega⟩
   by_cases ac:¬8∣s
   .have g:=bound _ (rect72 u v 10 7 1023 65 ((4*S.U.natDegree+1500)/10) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    exact .inl ⟨n,by omega⟩
   by_cases lo:y<=6912
   .exact .inr (.inr (.inr (.inr (.inr (.inr ⟨lo,by omega⟩)))))
   have g:=bound _ (rect72 u v 11 3 2047 40 ((4*S.U.natDegree+1500)/10) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inl ⟨n,by omega⟩
  obtain ⟨u,v⟩:=axes72 f l s 63 pd (by omega) (by omega)
  by_cases aa:¬2∣s
  .have g:=bound _ (rect72 u v 12 31 255 105 ((17770+3*S.U.natDegree)/11) 5 (s/1) rfl (by omega) (by use s/2;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases ab:¬4∣s
  .have g:=bound _ (rect72 u v 11 15 511 81 ((17770+3*S.U.natDegree)/11) 4 (s/2) rfl (by omega) (by use s/4;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  by_cases ac:¬8∣s
  .have g:=bound _ (rect72 u v 11 7 1023 57 ((17770+3*S.U.natDegree)/11) 3 (s/4) rfl (by omega) (by use s/8;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   exact .inr (.inl ⟨by omega,by omega⟩)
  have g:=bound _ (rect72 u v 9 3 2047 31 ((17770+3*S.U.natDegree)/11) 2 (s/8) rfl (by omega) (by use s/16;omega) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
  exact .inr (.inl ⟨by omega,by omega⟩)
 by_cases x:s=32
 .subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  .refine Or.inr (Or.inr (Or.inl ⟨by omega,r 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩))
   intro i;have g:=uAqA f sp t (Or.inr rfl) (by decide) lo i
   omega
  exact (w (pr32_75 f l sp q pd (by omega) tail hi)).imp_right Or.inl
 by_cases e:s=16
 .subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+8)
  .refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,r 2048 (Or.inr (Or.inl rfl)) (by omega) ?_⟩)))
   intro i;have g:=uAqA f sp t (Or.inl rfl) (by decide) lo i
   omega
  by_cases o:(p+C a*(Polynomial.X^16*S.e)).natDegree=S.e.natDegree+12
  .have dr:1024<=d:=by
    refine r 1024 (Or.inl rfl) (by omega) ?_
    intro i;have g:=uAqA f sp t (Or.inl rfl) (by decide) (le_of_eq o) i
    omega
   refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,dr,?_⟩))))
   by_cases ad:p.natDegree<=36
   .obtain ⟨u,_⟩:=axes72 f l 16 36 pd (by decide) (by omega)
    have v:Axis S 1 512 36 (512*S.e.natDegree) (512*12):=
     uArP (b:=1) f l sp q (by decide) (Or.inr rfl) _ _ (by omega) o (by decide)
    have g:=bound _ (rect72 u v 17 3 2047 53 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   by_cases ae:p.natDegree<=46
   .obtain ⟨u,_⟩:=axes72 f l 16 46 pd (by decide) (by omega)
    have v:Axis S 1 512 46 (512*S.e.natDegree) (512*12):=
     uArP (b:=1) f l sp q (by decide) (Or.inr rfl) _ _ (by omega) o (by decide)
    have g:=bound _ (rect72 u v 21 3 2047 57 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
    omega
   obtain ⟨u,_⟩:=axes72 f l 16 63 pd (by decide) (by omega)
   have v:Axis S 1 512 63 (512*S.e.natDegree) (512*12):=
    uArP (b:=1) f l sp q (by decide) (Or.inr rfl) _ _ (by omega) o (by decide)
   have g:=bound _ (rect72 u v 18 3 2047 46 ((7600+S.U.natDegree)/4) 2 3 rfl rfl (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
   omega
  exact (w (pr16_75 f l sp q pd (by omega) tail hi o)).imp_right Or.inl
 have he:s=48:=by omega
 obtain ⟨u,v⟩:=axes72 f l s 63 pd (by omega) (by omega)
 have g:=bound _ (rect72 u v 8 1 4095 16 ((69631+S.U.natDegree)/16) 1 3 rfl (by omega) (by decide) (by decide) (by decide) (by rw[f.len];decide) (by omega) (by decide))
 exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩)))))
end
def Cases (z y m d:ℤ):Prop:=
 ( y<=7000 \/ 13568<=y \/ 11*m<=20480+3*y \/
 (4*z+8192<=y /\ 4096<=d) \/ (4*z+4096<=y /\ y<=8448) \/
 (4*z+4096<=y /\ y<=8960 /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9216<=y /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9472<=y /\ 15*m<=61439+y) \/
 (4*z+4096<=y /\ 10240<=y /\ 13*m<=53247+y)) /\
 (y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y))
lemma gain72 (f:ℕ->ℤ)(y z:ℤ)(e:0<=y-4*z)(cap:∀i,f i<=8*z+(y-4*z)):
 ∃d:ℤ,0<=d /\ 0<=y-4*z-d /\ (∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d):=by
 by_cases a:4*z+4096<=y /\ ∀i,f i<=8*z+(y-4*z-4096)
 .exact ⟨4096,by decide,by omega,a.2,by intros;omega⟩
 by_cases c:4*z+2048<=y /\ ∀i,f i<=8*z+(y-4*z-2048)
 .refine ⟨2048,by decide,by omega,c.2,?_⟩
  rintro k (rfl|rfl|rfl) low ok
  .decide
  .exact le_rfl
  .exact False.elim (a ⟨low,ok⟩)
 by_cases b:4*z+1024<=y /\ ∀i,f i<=8*z+(y-4*z-1024)
 .refine ⟨1024,by decide,by omega,b.2,?_⟩
  rintro k (rfl|rfl|rfl) low ok
  .exact le_rfl
  .exact False.elim (c ⟨low,ok⟩)
  .exact False.elim (a ⟨low,ok⟩)
 refine ⟨0,by decide,by omega,by simpa using cap,?_⟩
 rintro k (rfl|rfl|rfl) low ok
 .exact False.elim (b ⟨low,ok⟩)
 .exact False.elim (c ⟨low,ok⟩)
 .exact False.elim (a ⟨low,ok⟩)
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
lemma pass72 (η:BF64 →+* F)(f:Frame S 256 8192 (linear η high6) (linear η low6) p)(z y m d:ℤ)(ze:z=64*S.e.natDegree)(q:y=S.U.natDegree)(bound:∀M:ℕ,Cut S M→m<=(M:ℤ))(g:∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,256*((hasseD i S.J S.e).natDegree:ℤ)<=8*z+(y-4*z-k))->k<=d):
 Cases z y m d:=by
 have w:S.U.natDegree=max (256*S.e.natDegree+128) (256*p.natDegree):=f.top;have b:(linear η high6).natDegree=8192:=udv η high6 13 unA.1 unA.2;have o:(linear η low6).natDegree=128:=udv η low6 7 ujt.1 ujt.2;have sp:=ueW η high6
 have n:(linear η high6).coeff 0=0:=by
  by_contra ne
  obtain ⟨j,hj⟩:=usv η high6 0 ne;exact (pow_ne_zero j (by decide:(2:ℕ)≠0)) hj.symm
 unfold Cases;refine ⟨?_,pass75 η f z y m d ze q bound g⟩
 by_cases yu:y<=7000
 .left;assumption
 right
 by_cases x:13568<=y
 .left;assumption
 right
 have c (ht:Cut S ((20480+3*S.U.natDegree)/11)):11*m<=20480+3*y:=by
  have:=bound _ ht;omega
 obtain le|lt:=le_or_gt p.natDegree S.e.natDegree
 .left
  exact c (smallLayer f b le (rank72 η) 1166 11 (by omega) (by decide) (by decide) (by omega) (by omega))
 obtain ⟨s,pd⟩:=Nat.exists_eq_add_of_le lt.le
 by_cases ne:¬16∣s
 .exact Or.inl (c (uAi8 f b s pd (by omega) (by omega) ne (by omega)))
 by_cases eq:s=32
 .subst s
  obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
  obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^32*S.e)).natDegree (S.e.natDegree+16)
  .refine Or.inr (Or.inl ⟨by omega,g 4096 (Or.inr (Or.inr rfl)) (by omega) ?_⟩)
   intro i;have l:=uAqA f sp n (Or.inr rfl) (by decide) lo i
   omega
  exact .inl (c (uCR3 f b sp o pd (by omega) tail hi))
 have cases: s=16\/s=48:=by omega
 by_cases v:40<=p.natDegree
 .have l:=bound _ (base48 f b s pd cases (by omega))
  exact .inr (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))))
 have t:=bound _ (base16 f b s pd cases (by omega))
 have e:s=16:=by omega
 subst s
 by_cases high:37<=p.natDegree
 .exact .inr (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))))
 by_cases r:p.natDegree<=33
 .exact .inr (.inr (.inl ⟨by omega,by omega⟩))
 obtain ⟨a,tail⟩:=trim72 f.en pd (by decide)
 obtain lo|hi:=le_or_gt (p+C a*(Polynomial.X^16*S.e)).natDegree (S.e.natDegree+12)
 .have h:1024<=d:=by
   refine g 1024 (Or.inl rfl) (by omega) ?_
   intro i;have l:=uAqA f sp n (Or.inl rfl) (by decide) lo i
   omega
  right;right;right
  obtain small|big:=le_or_gt p.natDegree 35
  .exact .inl ⟨by omega,by omega,by omega,h⟩
  exact .inr (.inl ⟨by omega,by omega,by omega,h⟩)
 exact .inl (c (uCR2 f b sp o pd (by omega) tail hi))
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end _Merged_ProbePass72
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.ucG.umB
open Polynomial ubl ubY ucB ubQ ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open ucw
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
lemma uA9U (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(j:ℕ)(J e:K[X])(x:J≠0)(o:e≠0)(g:A.secondG B=J^(2^j))(c:B.den=e^(2^j))(num:2^j*J.natDegree=524288+B.den.natDegree)(b:Finset L)(d:ℤ):
  let U:=alphaY (C A.eta) B.num B.den;let y:ℤ:=U.natDegree;let z:ℤ:=B.den.natDegree;let H:ℤ:=((2^j:ℕ):ℤ)
  (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->
   (∀i,4*H*((e.map jK*hasseDeriv i (J.map jK)+J.map jK*hasseDeriv i (e.map jK)).natDegree:ℤ)
     <=8*z+(y-4*z-k))->k<=d)-> min H 2048=64->Cases z y (Mass (A.secondG B) U b) d:=by
 intro U y z H reb hh
 have hj:j=6:=by
  have w:((2^j:ℕ):ℤ)=64:=by unfold H at hh;omega
  have h:(2:ℕ)^j=2^6:=by exact_mod_cast w
  exact Nat.pow_right_injective (by decide:2>(1:ℕ)) h
 subst j
 by_cases big:16384<=y
 .exact ⟨Or.inr (.inl (by omega)),Or.inr (.inl big)⟩
 have ld: (linear emb low6).natDegree=128:=udv emb low6 7 ujt.1 ujt.2;have l: (linear emb high6).natDegree=8192:=udv emb high6 13 unA.1 unA.2
 obtain ⟨S,a,f,ej,_,dy,_,dz,bound⟩:=uAHP A B 6 J e x o g c num b low6 high6 8192
  (by decide) ld split6
 change S.U.natDegree=U.natDegree at dy;change B.den.natDegree=64*S.e.natDegree at dz;change Frame S 256 8192 (linear emb high6) (linear emb low6) a at f
 have de:S.e=e:=by
  have m:=A.u0d B 6 J e g c (linear emb low6) (linear emb high6) ld split6;change U.natDegree=max (128+4*B.den.natDegree) (256*(J+linear emb high6*e).natDegree) at m;have tt:S.U.natDegree=max (256*S.e.natDegree+128) (256*a.natDegree):=f.top
  have r:linear emb high6*(S.e-e)=J+linear emb high6*e-a:=by
   rw[<-ej,f.ej];linear_combination -(linear emb high6*e)*CharTwo.two_eq_zero (R:=K[X])
  by_contra ne
  have v:linear emb high6≠0:=by intro n;rw[n,natDegree_zero] at l;omega
  have le:=(natDegree_sub_le (J+linear emb high6*e) a);rw[<-r,natDegree_mul v (sub_ne_zero.mpr ne),l] at le;unfold y at big;omega
 apply pass72 emb f z y _ d (by unfold z;omega) (by unfold y;omega)
   (fun t ht=>bound t (f.witness ht))
 intro k ok low cap;apply reb k ok low;intro i;change 256*((hasseD i (J.map jK) (e.map jK)).natDegree:ℤ)<=_;rw[hasseD_map,natDegree_map_eq_of_injective (algebraMap K L).injective,<-ej,<-de];exact cap i
end ProximityPrize.SubmissionBinaryLower.ucG.umB
end
set_option maxHeartbeats 1400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open ucG.umB
def Cuts72 (z y m d:ℚ):Prop:=
 ( y<=7000 \/ 13568<=y \/ 11*m<=20480+3*y \/
 (4*z+8192<=y /\ 4096<=d) \/ (4*z+4096<=y /\ y<=8448) \/
 (4*z+4096<=y /\ y<=8960 /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9216<=y /\ 15*m<=61439+y /\ 1024<=d) \/
 (4*z+4096<=y /\ 9472<=y /\ 15*m<=61439+y) \/
 (4*z+4096<=y /\ 10240<=y /\ 13*m<=53247+y)) /\
 (y<=5376\/16384<=y\/(y<=9344/\10*m<=4*y+1500)\/(9472<=y/\11*m<=17770+3*y)\/(y=4*z+8192/\4096<=d)\/(y=4*z+4096/\2048<=d)\/(y=4*z+4096/\1024<=d/\4*m<=7600+y)\/(y=4*z+12288/\16*m<=69631+y)\/(y<=6912/\4*z+2048<=y))
def uAnw (P:ℤ)(sel:FifthJet.Trial)(z y Δ S W:ℚ):Prop:=
  4*S+42*P<=21*(8*z+(y-4*z))+12*max 0 Δ /\
  match sel with
  | .psi=>2*W+10*P<=28*z+5*(y-4*z)+2*max 0 Δ
  | .aux=>2*W+10*P<=36*z+5*(y-4*z)
  | .skip=>2*W<=0
lemma uAZ9 {P z y Δ d S W:ℤ} {sel:FifthJet.Trial}(extra:2*P<=d)(g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)(p:2*W<=sel.umu z (y-4*z-d) Δ):
 uAnw P sel z y Δ S W:=by
 constructor
 .exact_mod_cast (show 4*S+42*P<=21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 .cases sel <;> simp only[FifthJet.Trial.umu] at p
  .exact_mod_cast (show 2*W+10*P<=28*z+5*(y-4*z)+2*max 0 Δ by omega)
  .exact_mod_cast (show 2*W+10*P<=36*z+5*(y-4*z) by omega)
  .exact_mod_cast p
lemma plus72 (f:ℕ->ℤ)(y z t:ℤ)(c:0<=t)(bound:4*z+t<=y)(cap:∀i,f i<=8*z+(y-4*z-t)):
 ∃d:ℤ,0<=d /\ 0<=y-4*z-d /\ (∀i,f i<=8*z+(y-4*z-d)) /\
 (∀k:ℤ,k=1024\/k=2048\/k=4096->4*z+k<=y->(∀i,f i<=8*z+(y-4*z-k))->k<=d) /\ t<=d:=by
 obtain ⟨d,dn,rest,ok,top⟩:=gain72 f y z (by omega) (fun i=>(cap i).trans (by omega))
 refine ⟨max d t,by omega,by omega,?_,fun k h a b=>(top k h a b).trans (le_max_left _ _),le_max_right _ _⟩
 intro i;have h:=ok i;have g:=cap i;omega
def ujI (P:ℤ)(sel:FifthJet.Trial)(z y j Δ S W:ℚ):Prop:=
 uAnw P sel z y Δ S W /\
 (P=64->sel=.psi->∃ d:ℚ,
   4*S+21*d<=21*(8*z+(y-4*z))+12*max 0 Δ /\
   2*W+5*d<=28*z+5*(y-4*z)+2*max 0 Δ /\
   Cuts72 z y j d)
lemma uDGY {P z y j Δ d S W:ℤ} {sel:FifthJet.Trial}(g:4*S<=21*(8*z+(y-4*z-d))+12*max 0 Δ)(p:2*W<=sel.umu z (y-4*z-d) Δ)(extra:2*P<=d)(a:P=64->Cases z y j d):ujI P sel z y j Δ S W:=by
 refine ⟨uAZ9 extra g p,?_⟩;intro b ψ;subst sel;simp only[FifthJet.Trial.umu] at p;refine ⟨d,?_,?_,?_⟩
 .exact_mod_cast (show 4*S+21*d<=21*(8*z+(y-4*z))+12*max 0 Δ by omega)
 .exact_mod_cast (show 2*W+5*d<=28*z+5*(y-4*z)+2*max 0 Δ by omega)
 .have t:=a b
  unfold Cases at t;unfold Cuts72;exact_mod_cast t
lemma uD1G {z y Δ d S W:ℤ} {sel:FifthJet.Trial}(a:0<=d)(g:4*S<=21*(8*z+(y-d))+12*max 0 Δ)(p:2*W<=sel.umu z (y-d) Δ):
  4*S<=21*(8*z+y)+12*max 0 Δ /\ 2*W<=sel.umu z y Δ:=by
 cases sel <;> simp only[FifthJet.Trial.umu] at * <;> omega
end ProximityPrize.SubmissionBinaryLower.ube.ubf
