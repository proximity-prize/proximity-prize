import ProximityPrize.SubmissionLower.LiftDistinct
import ProximityPrize.SubmissionLower.PageRush18
import ProximityPrize.SubmissionLower.RouteFixed20
import ProximityPrize.SubmissionLower.JetVolume7111
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
set_option synthInstance.maxHeartbeats 180000
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
namespace dRo.dRq
noncomputable section
open Polynomial MvPolynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open kbE (Parameter kbC Seed kbN Exponent kgn genericPoint liftAt residue)
open kbF (kbA kb6 keQ keS keR fyV kcC kdv kcP kcD kdz kdx other_invol kgz kgo kfU kfV)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open scoped Polynomial BigOperators
def kgM{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  (i:Fin 2)(Lpole g:ℕ):Submodule L dZ1 where
 carrier:={P | ∀r≤g,
  (MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^(Lpole-2*r)):fuu) ∣
   fuv (D.block i) (fuC i Crt) (kgc i r P)}
 zero_mem':=fun r _=>by simp
 add_mem':=fun {P Q} hP hQ r hr=>by
  rw[map_add,map_add];exact dvd_add (hP r hr) (hQ r hr)
 smul_mem':=fun c {P} hP r hr=>by
  rw[map_smul,map_smul,Algebra.smul_def];exact dvd_mul_of_dvd_right (hP r hr) _
def kgL{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  (i:Fin 2)(Lpole g:ℕ):Submodule L dZ1 where
 carrier:={P | ∀m:ℕ,kfa i m P∈kgM Crt i Lpole g}
 zero_mem':=fun m=>by rw[map_zero];exact Submodule.zero_mem _
 add_mem':=fun {P Q} hP hQ m=>by rw[map_add];exact Submodule.add_mem _ (hP m) (hQ m)
 smul_mem':=fun c {P} hP m=>by rw[map_smul];exact Submodule.smul_mem _ c (hP m)
lemma kgh{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  (i:Fin 2)(Lpole g r:ℕ){P:dZ1}
  (hP:P∈kgL Crt i Lpole g):
  kgc (ke9 i) r P∈kgL Crt i Lpole g:=by
 intro m
 rw[kfb]
 exact Submodule.smul_mem _ _ (hP (m+r))
lemma keq{h:ℕ}{D:dZ0 h}(Crt:dZR D)
  (i:Fin 2)(Lpole g:ℕ){P:dZ1}
  (hP:P∈kgL Crt i Lpole g):
  P∈kgM Crt i Lpole g:=by
 classical
 let N:ℕ:=P.support.sup fun e=>(P.coeff e).support.sup fun a=>
  ((P.coeff e).coeff a).support.sup fun s=>s (ke9 i)
 have hN:∀e a s,ftM P e a s≠0→s (ke9 i)≤N:=by
  intro e a s hnz
  have hs:s∈((P.coeff e).coeff a).support:=MvPolynomial.mem_support_iff.mpr hnz
  have ha:a∈(P.coeff e).support:=
   Polynomial.mem_support_iff.mpr (fun h=>hnz (by simp[ftM,h]))
  have he:e∈P.support:=
   MvPolynomial.mem_support_iff.mpr (fun h=>hnz (by simp[ftM,h]))
  exact(Finset.le_sup (f:=fun s:Exponent=>s (ke9 i)) hs).trans
   ((Finset.le_sup (f:=fun a=>((P.coeff e).coeff a).support.sup fun s=>s (ke9 i)) ha).trans
    (Finset.le_sup (f:=fun e=>(P.coeff e).support.sup fun a=>
     ((P.coeff e).coeff a).support.sup fun s=>s (ke9 i)) he))
 have hsum:=kgk i N P hN
 intro r hr
 rw[hsum,map_sum,map_sum]
 refine Finset.dvd_sum fun m _=> ?_
 have hcomm:kgc i r
   (kfa i m P*MvPolynomial.C (Polynomial.C (MvPolynomial.X (ke9 i)^m))) =
   kgc i r (kfa i m P) *
    MvPolynomial.C (Polynomial.C (MvPolynomial.X (ke9 i)^m)):=by
  have hoth_ne:ke9 i≠i:=by fin_cases i<;>decide
  apply MvPolynomial.ext;intro e
  apply Polynomial.ext;intro a
  apply MvPolynomial.ext;intro s
  change ftM (kgc i r _) e a s =
   (((kgc i r (kfa i m P) *
    MvPolynomial.C (Polynomial.C (MvPolynomial.X (ke9 i)^m))).coeff e).coeff a).coeff s
  rw[kco,kfT,mul_comm (kfa i m P),
   MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,MvPolynomial.X_pow_eq_monomial,
   MvPolynomial.coeff_monomial_mul',mul_comm (kgc i r (kfa i m P)),
   MvPolynomial.coeff_C_mul,Polynomial.coeff_C_mul,MvPolynomial.coeff_monomial_mul']
  have hiff:Finsupp.single (ke9 i) m≤ s+Finsupp.single i r↔
    Finsupp.single (ke9 i) m≤ s:=by
   constructor<;>intro h j
   · have hj:=h j
     by_cases hji:j=ke9 i
     · subst hji;simpa[Finsupp.single_eq_of_ne hoth_ne] using hj
     · simp[Finsupp.single_eq_of_ne hji]
   · exact(h j).trans (by simp)
  by_cases hle:Finsupp.single (ke9 i) m≤ s
  · rw[if_pos (hiff.mpr hle),if_pos hle,one_mul,one_mul]
    change ((s i+r).choose r:L)*_=ftM (kgc i r (kfa i m P)) e a
     (s-Finsupp.single (ke9 i) m)
    rw[kco,kfT]
    have hsi:(s-Finsupp.single (ke9 i) m) i=s i:=by
     simp[Finsupp.single_eq_of_ne hoth_ne.symm]
    have hsub:s+Finsupp.single i r-Finsupp.single (ke9 i) m =
      s-Finsupp.single (ke9 i) m+Finsupp.single i r:=by
     ext j
     have hjm:=hle j
     simp only[Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply] at hjm ⊢
     split_ifs<;>omega
    rw[hsi,hsub]
  · rw[if_neg (fun h=>hle (hiff.mp h)),if_neg hle,mul_zero]
 rw[hcomm,map_mul]
 exact dvd_mul_of_dvd_left (hP m r hr) _
end
end dRo.dRq
namespace dRp.adI
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open dRo.dRq
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
variable{h g n:ℕ}{D:dZ0 h}{Crt:dZR D}{i:Fin 2}{P:dZ1}
lemma kg3(hv:P∈kgL Crt i n g)(a:ℕ):
  (src (ke9 i))^[a] P∈kgL Crt i n g:=by
 induction a with
 | zero=>exact hv
 | succ k ih=>
  rw[Function.iterate_succ_apply', ←kdO]
  exact kgh Crt i n g 1 ih
lemma khl.ke3(hv:P∈kgL Crt i n g)
  {a:ℕ}(ha:a≤g):
  khl (D.block i) (fuC i Crt) (n-2*a) ((src i)^[a] P):=by
 have hq:=keq Crt i n g hv
 have h0:MvPolynomial.C ((block (D.block i))^(n-2*a))∣shift (D.block i)
   (fuC i Crt) (kgc i a P):=hq a ha
 rw[map_pow] at h0
 rw[khl,kdR,map_nsmul,nsmul_eq_mul]
 exact dvd_mul_of_dvd_right h0 _
end
end dRp.adI
namespace baw.Lift
section
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
open dZX.dZY (ft7)
open K1 (node)
open dZV (dZZ)
open kbI (line hOl kcp ke6)
open ieG (akH kei beZ keh)
variable{D w t u A₀ A₁ k W m τ C q:ℕ}{P:dZ1}
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
variable{h a b n v j:ℕ}{Dpole:dZ0 h}{Crt:dZR Dpole}
variable{U:Polynomial L}
lemma kej{r l:ℕ}(hsplit:2*h≤C)(hc:C≤τ)(he:r+l≤j)
  (ad3:τ*j+2*h*a+C*b≤v):
  τ*r+2*h*(l+a)+C*b≤v∧τ*r+2*h*a+C*(l+b)≤v:=by
 have hu:=Nat.mul_le_mul_left τ he
 have ht:=Nat.mul_le_mul_right l hc
 have ht':=Nat.mul_le_mul_right l (show 2*h≤τ by omega)
 simp only[Nat.mul_add] at *
 omega
end
end
section
noncomputable section
open dZX.dZY.kbM (kbL keb kec kfm kfn)
open K1 (I K p)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR d0b kfX kbG kfL)
open dZX.dZY (dZ1 fuu hasse2 kdJ kdL kdH kdK kc7)
open dRo.dRq dRp.adI
open scoped Classical
open dZX.dZY (ft7)
open K1 (node)
open dZV (dZZ)
open kbI (line hOl kcp ke6)
open ieG (akH kei beZ keh)
variable{D w t u A₀ A₁ k W m τ C q:ℕ}{P:dZ1}
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
variable{h a b n v j:ℕ}{Dpole:dZ0 h}{Crt:dZR Dpole}
variable{U:Polynomial L}
lemma keE{g:ℕ}(m₀:aeH (Dpole.block 0) (C) q)(m₁:aeH (Dpole.block 1) (C) q)
  (hres:kbG Dpole z f)
  (h0:P∈kgL Crt 0 n g)
  (h1:P∈ful Crt 1 n 0)
  (hu:∀i,Admissible Dpole z U i)(hg:v≤g)(hl:6≤2*h)(hsplit:2*h≤C)(hc:C≤τ)(ad3:τ*j+2*h*a+C*b≤v)
  (ih:∀r<j, ∀l d,τ*r+2*h*l+C*d≤v →
   dZZ (specialize (mixed l d P) z) (a7X f) (r+1)):
  ((Dpole.block 0)^(n-2*a)*(Dpole.block 1)^n) ∣
   m₁.weight b*atL ((tangent U)^[j] (mixed a b P)) z (a7X f):=by
 apply Dpole.coprime.pow.mul_dvd
 · have hkeep:=kg3 h0 b
   rw[show dZW.ke9 0=1 by decide] at hkeep
   have ha:a≤g:=by
    have he:=Nat.mul_le_mul_right a (show 1≤2*h by omega)
    rw[one_mul] at he
    omega
   have he:=khl.ke3 hkeep ha
   rw[mixed,(kfZ 1 0).iterate_iterate b a]
   apply dvd_mul_of_dvd_right _ _
   have hlower:kbR z (a7X f) 0 j ((src 0)^[a] ((src 1)^[b] P)):=by
    intro r l hr hl'
    rw[←Function.iterate_add_apply,(kfZ 0 1).iterate_iterate (l+a) b]
    exact ih r hr (l+a) b (kej hsplit hc hl' ad3).1
   have hh:=(kfC.start he).kbZ hres hlower (hu 0)
   rw[one_mul] at hh
   exact hh
 · have hkeep:=kd3 h1 a
   rw[show dZW.ke9 1=0 by decide] at hkeep
   have he:=khl.ke2 hkeep (a:=0) le_rfl
   rw[Function.iterate_zero_apply] at he
   apply m₁.kcG he b hres (hu 1)
   intro r l hr hl'
   rw[←Function.iterate_add_apply]
   exact ih r hr a (l+b) (kej hsplit hc hl' ad3).2
theorem d0e{g:ℕ}(m₀:aeH (Dpole.block 0) (C) q)(m₁:aeH (Dpole.block 1) (C) q)
  (hP:P∈fub D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈ft7 word S)(hdeg:(a7X f).natDegree≤k)
  (akt:Finset I)(hcard:T≤akt.card)
  (hhits:∀j∈akt,(a7X f).eval (d0b j)=word j)
  (hres:kbG Dpole z f)(hnode:∀i j,(Dpole.block i).eval (d0b j)≠0)
  (h0:P∈kgL Crt 0 n g)
  (h1:P∈ful Crt 1 n 0)
  {b₀:ℕ}(hsize:T+2*b₀+2≤k+τ)(hsmall:h<p)(hspan:T+2*b₀+2<p)
  (hroots:∀i,(Dpole.block i).natDegree≤b₀+(Dpole.block i).roots.toFinset.card)(hg:v≤g)(hl:6≤2*h)(hsplit:2*h≤C)(hc:C≤τ)(hv:v<6*p)
  (hbase:W+v≤S*T+2*h*n)
  (ad3:τ*m+2*h*a+C*b≤v):
  dZZ (specialize (mixed a b P) z) (a7X f) (m+1):=by
 have hn₀:=(Dpole.monic 0).ne_zero
 have hn₁:=(Dpole.monic 1).ne_zero
 obtain⟨A,hsub,hcardA⟩:=Finset.exists_subset_card_eq hcard
 let R:=akH d0b A
 have hR:R≠0:=(beZ d0b A).ne_zero
 have hlen:R.natDegree=T:=(kei _ _).trans hcardA
 let:CharP L p:=charP_of_injective_ringHom (algebraMap K L).injective p
 have hh₀ (i) (u:ℕ) (hu:0<u) (ht:u≤(Dpole.block i).natDegree):(u:L)≠0:=by
  rw[Dpole.degree] at ht
  exact fun cz=>Nat.not_dvd_of_pos_of_lt hu (lt_of_le_of_lt ht hsmall)
   ((CharP.cast_eq_zero_iff L p _).mp cz)
 obtain⟨V,fh,rank,hvDir⟩:=kbJ.kek R Dpole.block
  (fun i=>kfL Dpole i (kfX z i)) (fun i=>Dpole.offset i*Dpole.constant i)
  (beZ d0b A) Dpole.monic hh₀ Dpole.determinant hroots
 letI:=fh
 have hdV (U) (hu:U∈V):U.natDegree≤T+2*b₀+2:=(hvDir U hu).1.trans (by omega)
 have hz (s:ℕ):∀l d,τ*s+2*h*l+C*d≤v →
   dZZ (specialize (mixed l d P) z) (a7X f) (s+1):=by
  induction s using Nat.strong_induction_on with
  | ind s ih=>
   intro l d hs
   let B:=Dpole.block 0^(n-2*l)*Dpole.block 1^n
   have hB:B≠0:=mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
   have hd:2*h*n≤B.natDegree+2*h*l:=by
    rw[show B=_ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
     Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
    have hh':=Nat.mul_le_mul_right h (show n≤n-2*l+2*l by omega)
    linarith only[hh']
   have hn (i:I):B.eval (d0b i)≠0:=by
    rw[show B=_ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
    exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
   apply kbI.ke7 _ _ V rank hdV (kfl hspan)
   intro U hu j hj
   have hjm:j≤ s:=Nat.le_of_lt_succ hj
   have hjt:=Nat.mul_le_mul_left τ hjm
   have hc':τ*j+2*h*l+C*d≤v:=by omega
   have hjp:j<p:=by
    have:=Nat.mul_le_mul_right j (hl.trans (hsplit.trans hc))
    omega
   have hU:=(hdV U hu).trans hsize
   have hr:R∣U:=(hvDir U hu).2.1
   have hmatch:∀i,Admissible Dpole z U i:=(hvDir U hu).2.2
   have he:atL ((tangent U)^[j] (mixed l d P)) z (a7X f)=0:=by
    apply khC (kex hP l d) hk hW (keC hp l d) hdeg A hcardA
     (fun i hi=>hhits i (hsub hi)) hB (m₁.khx d)
     hn hr hU (keE m₀ m₁ hres h0 h1 hmatch hg hl hsplit hc hc' (fun r hr=>ih r (by omega)))
    have:=m₁.khw d
    omega
   rw[kgI] at he
   exact(mul_eq_zero.mp he).resolve_left (kdg hjp).ne_zero
 exact hz m a b ad3
end
end
end baw.Lift
noncomputable section
namespace ahk.Geo.baE
open abk.Geometry MvPolynomial Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{α σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:α→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{t n d:ℕ}{g:MvPolynomial σ Ω}{b:ℚ}{u:Finset α}
variable{D:Submodule Ω (MvPolynomial σ Ω)}
variable{l:List (Submodule Ω (MvPolynomial σ Ω))}
def khr(x:α→σ→Ω)(u:Finset α)(n:ℕ)(P:Ideal A):ℚ:=
 ∑z∈u,(fAl (x z)).mass n P
theorem khs(hp:P.IsPrime)(hd:dim P=0)(hi:Set.InjOn x ↑u):
  khr x u 0 P≤mixed P []:=by
 have hn:1≤mixed P []:=by
  have hh:=affineDegree_pos hp.ne_top
  rw[←ifC,deg,hd,List.replicate_zero,mixed] at hh
  unfold mixed
  exact_mod_cast Int.add_one_le_iff.mpr (show(0:ℤ)<_ by exact_mod_cast hh)
 apply le_trans _ hn
 by_cases he:∃z∈u,x z∈zeroLocus Ω P
 · obtain⟨z,hz,h⟩:=he
   rw[khr,Finset.sum_eq_single_of_mem z hz]
   · exact kfx hp hd
   intro y hy hyz
   apply kfu
   intro h'
   have hl:P≤afE (x z) 1:=fun f hf=>afF.mpr (h f hf)
   have ha:P=afE (x z) 1:=hl.eq_or_lt.resolve_right fun he=>
    (show ¬ dim (afE (x z) 1)<dim P by omega)
     (hHz hp he (kcf _).ne_top)
   apply hyz
   apply hi hy hz
   ext i
   have hu:MvPolynomial.X i-C (x z i)∈P:=by
    rw[ha,afF,map_sub,aeval_X,aeval_C];exact sub_self _
   have hm:=h' _ hu
   rw[map_sub,aeval_X,aeval_C] at hm
   exact sub_eq_zero.mp hm
 · push Not at he
   unfold khr
   rw[Finset.sum_eq_zero (fun z hz=>kfu (he z hz))]
   exact zero_le_one
end ahk.Geo.baE
end
noncomputable section
namespace ahk.Geo.ahm
section
section
open baw baw.baA abk.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
section
namespace aiU
variable{a b r v μ:ℚ}{Δ:Finset K}{X₀:K→Fin 2→Ω}{k:ℕ}
private theorem kfr(hl:1/3*b<a)(hk:a≤b):
  (89/15*a-7/3*(b-a))*(a-17/250*b)^2 -
   (4*a^2+4001/1000*a*(a-17/250*b))*(a-1/3*b)≥0:=by
 rcases le_total a (9/10*b) with h|h
 · let L:=(9/10*b-a)*(30/17)
   let R:=(a-1/3*b)*(30/17)
   have:0≤L:=mul_nonneg (sub_nonneg.mpr h) (by norm_num)
   have:0≤R:=mul_nonneg (sub_nonneg.mpr hl.le) (by norm_num)
   refine le_trans (b:=752419/25312500*L^3+10525463/112500000*L^2*R +
    150713/9000000*L*R^2+5873/4687500*R^3) (by positivity) ?_
   exact le_of_eq (by unfold L R;ring)
 · let L:=(b-a)*10
   let R:=(a-9/10*b)*10
   have:0≤L:=mul_nonneg (sub_nonneg.mpr hk) (by norm_num)
   have:0≤R:=mul_nonneg (sub_nonneg.mpr h) (by norm_num)
   refine le_trans (b:=5873/4687500*L^3+22003/15000000*L^2*R +
    43601/37500000*L*R^2+759/625000*R^3) (by positivity) ?_
   exact le_of_eq (by unfold L R;ring)
private theorem agx(hb:0<b)(hk:a≤b)(hl:1/3*b<a)
  (hd:r*a≤17/250*b):
  r<1∧cost r*(a-1/3*b)+7/3*(b-a)≤89/15*a:=by
 have ha:0<a:=by linarith
 have ht:0<a-17/250*b:=by linarith
 have hu:17/250*b/a<1:=(div_lt_iff₀ ha).mpr (by linarith)
 have he:=(le_div_iff₀ ha).mpr hd
 refine⟨he.trans_lt hu,le_trans (add_le_add_left
  (mul_le_mul_of_nonneg_right (cost_mono he hu) (sub_nonneg.mpr hl.le)) _) ?_⟩
 unfold cost
 rw[max_mul_of_nonneg _ _ (sub_nonneg.mpr hl.le),←max_add_add_right]
 refine max_le (by linarith only[hk]) ?_
 rw[show 1-17/250*b/a=(a-17/250*b)/a by field_simp]
 have ht':0<a*250-17*b:=by linarith
 field_simp
 try field_simp
 linarith only[kfr hl hk]
private theorem upper(hb:0≤b)(r:ℚ):ajs (1/3) b r≤r*(r-1/3*b):=by
 unfold ajs
 rcases le_total r b with h|h
 · rw[min_eq_right h]
 rw[min_eq_left h]
 exact mul_le_mul h (by linarith) (by linarith) (hb.trans h)
/-- Once the power exceeds one third of the cap, a double point
is the worst case in the correction for higher multiplicity. -/
private theorem agl(hb:0<b)(hk:a≤b)(hl:1/3*b<a)(n:ℕ):
  ajs (1/3) b (a*(n:ℚ))≤(if 0<n then a*(a-1/3*b) else 0) +
   7/6*a*(b-a)*((n:ℚ)*(n-1)):=by
 have ha:0<a:=by linarith
 have hn:n=0∨n=1∨n=2∨3≤n:=by omega
 rcases hn with rfl|rfl|rfl|hn
 · simp[ajs,min_eq_right hb.le]
 · simp[ajs,min_eq_right hk]
 · norm_num[ajs]
   rcases le_total (a*2) b with h|h
   · rw[min_eq_right h]
     linarith only[mul_nonneg ha.le (sub_nonneg.mpr h)]
   rw[min_eq_left h]
   linarith only[mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h)]
 have ht:3≤(n:ℚ):=by exact_mod_cast hn
 have hx:b≤a*n:=by linarith only[hl,mul_le_mul_of_nonneg_left ht ha.le]
 rw[if_pos (by omega:0<n),ajs,min_eq_left hx]
 have hh:6≤(n:ℚ)*(n-1):=by nlinarith only[ht,sq_nonneg ((n:ℚ)-3)]
 have he:=mul_le_mul_of_nonneg_left hh (mul_nonneg ha.le (sub_nonneg.mpr hk))
 linarith only[he,mul_nonneg (sub_nonneg.mpr hk) (show 0≤6*a-2/3*b by linarith)]
private theorem combine(hb:0≤b)(hv:0≤v)(hr:0≤r):
  ajs (1/3) b (v+r)≤ajs (1/3) b v+ajs (1/3) b r+2*v*r:=by
 have hx:min b (v+r)=min b (min b v+min b r):=by
  rcases le_total v b with a|a
  · rw[min_eq_right a]
    rcases le_total r b with h|h
    · rw[min_eq_right h]
    rw[min_eq_left h,min_eq_left (by linarith:b≤v+r),min_eq_left (by linarith:b≤v+b)]
  rw[min_eq_left a,min_eq_left (by linarith:b≤v+r),
   min_eq_left (le_add_of_nonneg_right (le_min hb hr))]
 have hm:ajs (1/3) b (v+r)=ajs (1/3) b (min b v+min b r):=by unfold ajs;rw[hx]
 rw[hm]
 refine(upper hb _).trans ?_
 unfold ajs
 linarith only[mul_le_mul (min_le_right b v) (min_le_right b r) (le_min hb hr) hv]
def charge(b:ℚ)(f:W₂):=89/15*area f+2/3*b*(length f+depth f)
private def pay(b a:ℚ)(f:W₂):=
 89/15*a^2*area f+2/3*b*a*(length f+depth f)
private theorem kft(hi:Set.InjOn X₀ (Δ:Set K))(hb:0<b)
  (hc:dQF X₀ Δ μ)(hf:Prime f)
  (ha:0≤a)(hk:a≤b)(hd:μ*depth f*a≤17/250*b):
  (∑z∈Δ,ajs (1/3) b (a*(ord (X₀ z) f:ℚ)))≤pay b a f:=by
 have hL:=add_nonneg (kd9 f) (kcO f)
 have hD:=diagonal hi hf
 have hA:=kbY f
 rcases le_or_gt a (1/3*b) with hl|hl
 · have hlight (n:ℕ):ajs (1/3) b (a*(n:ℚ))≤a^2*((n:ℚ)*(n-1)):=by
    refine(upper hb.le _).trans ?_
    linarith only[mul_le_mul_of_nonneg_right hl (mul_nonneg ha (Nat.cast_nonneg (α:=ℚ) n))]
   refine(sum_le_sum (fun z (_:z∈Δ)=>hlight (ord (X₀ z) f))).trans ?_
   rw[←mul_sum]
   refine(mul_le_mul_of_nonneg_left hD (sq_nonneg a)).trans ?_
   unfold pay
   linarith only[mul_nonneg (mul_nonneg hb.le ha) hL,mul_nonneg (sq_nonneg a) hA]
 obtain⟨hu,he⟩:=agx hb hk hl hd
 have hp:=hc _ hf hu
 refine(sum_le_sum fun z (_:z∈Δ)=>agl hb hk hl (ord (X₀ z) f)).trans ?_
 rw[sum_add_distrib,←mul_sum]
 have hs: ∑z∈Δ,(if 0<ord (X₀ z) f then a*(a-1/3*b) else 0) =
   a*(a-1/3*b) * ∑z∈Δ,(if 0<ord (X₀ z) f then (1:ℚ) else 0):=by
  rw[mul_sum]
  simp
 rw[hs]
 refine(add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sub_nonneg.mpr hl.le)))
  (mul_le_mul_of_nonneg_left hD (mul_nonneg (by positivity) (sub_nonneg.mpr hk)))).trans ?_
 unfold pay
 linarith only[mul_le_mul_of_nonneg_right he (mul_nonneg ha hA),
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hL]
private theorem kfp(hi:Set.InjOn X₀ (Δ:Set K))(hb:0<b)
  (hc:dQF X₀ Δ μ)(hf:Prime f)(hm:0≤μ)
  (hd:μ*depth (f^k)≤17/250*b):
  score X₀ Δ (1/3) b (f^k)≤charge b (f^k):=by
 let a:=min b (k:ℚ)
 have ha:0≤a:=le_min hb.le (Nat.cast_nonneg _)
 have hk:a≤k:=min_le_right _ _
 rw[(kfq hf.ne_zero k).2,←mul_assoc,mul_right_comm] at hd
 have he:=(mul_le_mul_of_nonneg_left hk (mul_nonneg hm (kcO f))).trans hd
 have hle:pay b a f≤pay b k f:=by
  have:=kbY f
  have:=add_nonneg (kd9 f) (kcO f)
  unfold pay
  gcongr
 have heq:pay b k f=charge b (f^k):=by
  unfold pay charge area
  rw[(kfq hf.ne_zero k).1,(kfq hf.ne_zero k).2]
  ring
 refine le_trans ?_ (hle.trans_eq heq)
 refine le_trans (le_of_eq ?_) (kft hi hb hc hf ha (min_le_left _ _) he)
 apply sum_congr rfl
 intro z _
 rw[ord_pow hf.ne_zero,Nat.cast_mul]
 exact kfG hb (Nat.cast_nonneg _) _ _
private theorem kfy(hi:Set.InjOn X₀ (Δ:Set K))(hb:0≤b)
  (hf:f≠0)(hq:q≠0)(hn:IsRelPrime f q)
  (h₁:score X₀ Δ (1/3) b f≤charge b f)(h₂:score X₀ Δ (1/3) b q≤charge b q):
  score X₀ Δ (1/3) b (f*q)≤charge b (f*q):=by
 have hu (z:K) (_:z∈Δ):
   ajs (1/3) b (ord (X₀ z) (f*q))≤ajs (1/3) b (ord (X₀ z) f) +
    ajs (1/3) b (ord (X₀ z) q)+2*((ord (X₀ z) f:ℚ)*ord (X₀ z) q):=by
  rw[ord_prod hf hq,Nat.cast_add,←mul_assoc]
  exact combine hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 refine(sum_le_sum hu).trans ?_
 simp only[sum_add_distrib,←mul_sum]
 unfold score charge area at *
 rw[length_mul hf hq,kcN hf hq]
 linarith only[h₁,h₂,cross hi hf hq hn,mul_nonneg (kd9 f) (kcO q),
  mul_nonneg (kcO f) (kd9 q)]
theorem kfR(hi:Set.InjOn X₀ (Δ:Set K))(hb:0<b)
  (hc:dQF X₀ Δ μ)(hm:0≤μ)
  (hf:f≠0)(hd:μ*depth f≤17/250*b):score X₀ Δ (1/3) b f≤charge b f:=by
 induction f using UniqueFactorizationMonoid.induction_on_coprime with
 | h0=>exact(hf rfl).elim
 | @h1 y hx=>
  have he (z:K):ord (X₀ z) y=0:=by
   apply Nat.eq_zero_of_not_pos
   rw[ord_pos hx.ne_zero]
   exact(hx.map (aeval (X₀ z))).ne_zero
  simp only[score,he,Nat.cast_zero,ajs,min_eq_right hb.le,zero_mul,sum_const_zero]
  exact add_nonneg (mul_nonneg (by norm_num) (kbY y))
   (mul_nonneg (by positivity) (add_nonneg (kd9 y) (kcO y)))
 | hpr i hp=>exact kfp hi hb hc hp hm hd
 | @hcp x y hq hx hy=>
  have h₁:=left_ne_zero_of_mul hf
  have h₂:=right_ne_zero_of_mul hf
  rw[kcN h₁ h₂,mul_add] at hd
  exact kfy hi hb.le h₁ h₂ hq
   (hx h₁ (le_trans (le_add_of_nonneg_right (mul_nonneg hm (kcO y))) hd))
   (hy h₂ (le_trans (le_add_of_nonneg_left (mul_nonneg hm (kcO x))) hd))
end aiU
end
section
variable{α:Type}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset α}
variable{X₀:α→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:a5j}{w:K}
open baE (fAl kfv kfw khs)
variable{S:List (Ideal (MvPolynomial (Fin 2) Ω))}
variable{u v:G (Fin 2)}{r s:α→ℕ}
theorem khu(hi:Set.InjOn X₀ (Δ:Set α))
  (hh:∀J∈S,J.IsPrime∧dim J=0):
  ∑z∈Δ,(S.map ((fAl (X₀ z)).mass 0)).sum≤(S.map (fun J=>mixed J [])).sum:=by
 induction S with
 | nil=>simp
 | cons J S ih=>
  obtain⟨hp,hd⟩:=hh J (List.mem_cons_self ..)
  simp only[List.map_cons,List.sum_cons,sum_add_distrib]
  exact add_le_add (khs hp hd hi) (ih (fun _ hj=>hh _ (List.mem_cons_of_mem _ hj)))
theorem khq(hi:Set.InjOn X₀ (Δ:Set α))
  (hf:f≠0)(hq:IsRelPrime f q)(hu:f∈aqf Ω u)(hv:q∈aqf Ω v)
  (hr:∀z∈Δ,f∈afE (X₀ z) (r z))(hs:∀z∈Δ,q∈afE (X₀ z) (s z)):
  ∑z∈Δ,(r z:ℚ)*s z≤(u 0:ℚ)*v 1+(u 1:ℚ)*v 0:=by
 have hn:NZ (Ideal.span {f}) q:=by
  intro y hy
  rw[Ideal.mem_span_singleton] at hy ⊢
  exact hq.dvd_of_dvd_mul_left hy
 have hd:dim (⊥ : Ideal W₂)≤1+1:=by simp
 have hd₁:=(NZ.bot hf).aFO hd
 rw[bot_sup_eq] at hd₁
 have hd₂:=hn.aFO (n:=0) hd₁
 obtain⟨S,hh⟩:=khy _ hd₂
 have hi':=khu (S:=S) hi (fun J hj=>⟨(hh.has J hj).1,(hh.has J hj).2.2⟩)
 rw[←kez]
 refine le_trans ?_ (hi'.trans ?_)
 · refine sum_le_sum fun z hz=> ?_
   have hx:=(fAl (X₀ z)).kcM (kfw (hr z hz)) hd ((NZ.bot hf).aFO hd)
   rw[kfj,mul_one,bot_sup_eq] at hx
   rw[mul_comm]
   exact(mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
    (((fAl (X₀ z)).kcM (kfw (hs z hz)) hd₁ hd₂).trans (hh.kdA _))
 have hl:hEW ([]:List S₂):=by simp[hEW]
 rw[keB]
 refine(Int.cast_le.mpr (hh.budget [] hl rfl)).trans ?_
 refine(hn.keA hl hd₁ (kcL Ω v) hv).trans ?_
 have hm:=(NZ.bot hf).keA (hl.cons (kcL Ω v)) hd (kcL Ω u) hu
 rwa[bot_sup_eq] at hm
theorem khp(hi:Set.InjOn X₀ (Δ:Set α))(hf:f≠0)(hh:q≠0)(hq:IsRelPrime f q):
  ∑z∈Δ,(ord (X₀ z) f:ℚ)*ord (X₀ z) q≤length f*depth q+depth f*length q:=by
 have hx:=khq (r:=fun z=>ord (X₀ z) f) (s:=fun z=>ord (X₀ z) q) hi hf hq (rectangle f) (rectangle q)
  (fun _ _=>(kgJ hf).mpr le_rfl)
  (fun _ _=>(kgJ hh).mpr le_rfl)
 simpa only[entry,length,depth] using hx
/-- The order of a bivariate polynomial at a marked point gives the
linear filtration used in the moving-system restriction theorem. -/
theorem kht(T:Finset (Fin 2→Ω)):
  aiS.kbH T ord:=by
 constructor
 · intro i _ f g hf hg
   exact ord_prod hf hg i
 · intro i _ n
   refine⟨(afE i n).restrictScalars Ω,?_⟩
   intro f
   change f∈afE i n↔_
   by_cases hf:f=0
   · simp[hf]
   rw[kgJ hf,or_iff_right hf]
/-- Bound the dimension of all sections of the indicated bidegree, with
the same vanishing conditions at each marked label. -/
theorem kd1{Δ:Finset K}{X₀:K→Fin 2→Ω}
  {μ u s:ℚ}{m d e:ℕ}(hi:Set.InjOn X₀ (Δ:Set K))
  (hc:dQF X₀ Δ μ)(hm:0≤μ)(hp:0< m)
  (hu:0≤u)(hl:u<1)(hs:μ*((1-s^2)*d)≤u*m)
  (hcut:aiS.aiR d e m s (cost u) Δ.card u)
  (V:S₂)[Module.Finite Ω V]
  (hdeg:∀f∈V,degreeOf 0 f≤e∧degreeOf 1 f≤d)
  (hord:∀f∈V, ∀z∈Δ,f∈afE (X₀ z) m):
  (finrank Ω V:ℚ)≤(d:ℚ)+e+1+s^2*d*e:=by
 classical
 obtain⟨c,hb⟩:=band hu hl
 have h₀:0≤c:=le_trans (by norm_num:(0:ℚ)≤2/3) hb.base
 have he:=Finset.card_image_of_injOn hi
 refine aiS.interpolate (b:=m) (u:=u) (kht (Δ.image X₀)) ?_ ?_ h₀ hb.bm1 hb.ratio
  ?_ ?_ ?_ V hdeg ?_
 · intro x f hf hz
   exact(ord_pos hf).mpr hz
 · intro p q h₁ h₂ hq T
   have hi':Set.InjOn (fun x:Fin 2→Ω=>x) (T:Set (Fin 2→Ω)):=
    fun _ _ _ _ h=>h
   exact khp hi' h₁ h₂ hq
 · intro G hG hg
   rw[Finset.sum_image hi]
   have hb':(0:ℚ)< m:=by exact_mod_cast hp
   simpa only[score,ajs,aav,area,length,depth,mul_assoc] using
    kfR hi hb hb' hc hm hG ((mul_le_mul_of_nonneg_left hg hm).trans hs)
 · intro hsmall G hG hg
   rw[Finset.sum_image hi]
   have hb':(0:ℚ)< m:=by exact_mod_cast hp
   simpa only[score,ajs,aiU.charge,area,length,depth,mul_assoc] using
    aiU.kfR hi hb' hc hm hG (((mul_le_mul_of_nonneg_left hg hm).trans hs).trans
     (mul_le_mul_of_nonneg_right hsmall hb'.le))
 · rw[he]
   exact hcut
 · intro f hf hf₀ i hi'
   obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hi'
   exact(kgJ hf₀).mp (hord _ hf z hz)
end
end
section
open MvPolynomial abk.Geometry Module aiS.Graph
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "V₂" => MvPolynomial (Fin 2) Ω
/-- A strict repeat-bound test pays zero for the entire residual coefficient space. -/
def ticket(d e:ℕ)(s:ℚ):ℚ:=
 if s=0 then 0 else (d:ℚ)+e+1+s^2*d*e
theorem kg6{Δ:Finset K}{X₀:K→Fin 2→Ω}
  {μ u s:ℚ}{m d e:ℕ}(hi:Set.InjOn X₀ (Δ:Set K))
  (hc:dQF X₀ Δ μ)(hm:0≤μ)(hp:0< m)
  (hu:0≤u)(hl:u<1)(hs:μ*((1-s^2)*d)≤u*m)
  (hcut:aiS.aiR d e m s (cost u) Δ.card u)
  (V:Submodule Ω V₂)[Module.Finite Ω V]
  (hdeg:∀f∈V,degreeOf 0 f≤e∧degreeOf 1 f≤d)
  (hord:∀f∈V, ∀z∈Δ,f∈afE (X₀ z) m):
  (finrank Ω V:ℚ)≤ticket d e s:=by
 unfold ticket
 split
 next h=>
  subst s
  have hs':μ*d≤u*m:=by simpa using hs
  have he:V= ⊥ := by
   refine le_bot_iff.mp ?_
   intro f hf
   rw[Submodule.mem_bot]
   by_contra hn
   obtain⟨he,hd⟩:=hdeg f hf
   have hh:=kfK hi hc hm hp hl hs' hn he hd (hord f hf)
   rcases hcut with (hcut|⟨_,_,_,hcut⟩)|⟨_,hbad,_⟩
   · linarith only[hh,hcut]
   · linarith only[hh,hcut,show(0:ℚ)≤ m*((d:ℚ)+e) by positivity]
   exact lt_irrefl _ hbad
  rw[he]
  simp
 exact kd1 hi hc hm hp hu hl hs hcut V hdeg hord
private theorem kcb{x:Fin 2→Ω}{m j:ℕ}{f g:V₂}
  (hf:aeval x f≠0)(h:f^j*g∈afE x m):g∈afE x m:=by
 by_cases hg:g=0
 · simp[hg]
 have hn:f≠0:=fun he=>hf (by rw[he,map_zero])
 have ho:=Nat.eq_zero_of_not_pos (mt (ord_pos hn).mp hf)
 rw[kgJ (mul_ne_zero (pow_ne_zero _ hn) hg),ord_prod (pow_ne_zero _ hn) hg,
  ord_pow hn,ho,mul_zero,zero_add] at h
 exact(kgJ hg).mpr h
/-- The restriction to an entire jet layer is priced jointly. The order
assumption is on the uncleared numerator before cancelling the common factor. -/
theorem kd0{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {D N:V₃}{j δ p m:ℕ}{μ u s:ℚ}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[Ω] Polynomial V₃)(W:Submodule Ω V)
  (hp:∀z,(P z).natDegree≤j+δ)(hj:∀z, ∀i<j,aiS.Graph.jet D N i (P z)=0)
  (hW:∀z,z∈W↔ ∀i<j+1,aiS.Graph.jet D N i (P z)=0)
  (a b w r:Fin 3→ℕ)(hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+a x)
  (hb:∀z x, ∀i≤δ,(P z).coeff (i+j)≠0 →
   degreeOf x ((P z).coeff (i+j))+(i+j)*a x≤b x)
  (hr:∀x,b x-j*a x+(δ-j)*w x≤r x)(ha:r 1<p)
  (he:∀t∈Δ,Z₅ t 4=Z₅ t 3^p)(hy:∀t∈Δ,Y₂ t= ![Z₅ t 3,Z₅ t 0])
  (hreg:∀t∈Δ,aeval (d4o (Z₅ t)) D≠0)
  (hvan:∀z t,t∈Δ→aiS.Graph.clear D N δ (Polynomial.hasseDeriv j (P z))∈afE (d4o (Z₅ t)) m)
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hm:0≤μ)(hm':0< m)(hu:0≤u)(hl:u<1)
  (hs:μ*((1-s^2)*r 0)≤u*m)
  (hcut:aiS.aiR (r 0) ↑(r 1+p*r 2) m s (cost u) Δ.card u):
  (finrank Ω V:ℚ)≤finrank Ω W+ticket (r 0) (r 1+p*r 2) s:=by
 refine aiS.Graph.axa hD hc P W hp hj hW a b w r hd hn hb hr ha
  (collapse p) (fun _ hf ht=>kcx hf ht)
  (fun f=> ∀t∈Δ,f∈afE (Y₂ t) m) ?_ ?_
 · intro z f hf t ht
   have ht':=hvan z t ht
   rw[hf] at ht'
   have ho:=kcz (he t ht) ht'
   rw[map_mul,map_pow] at ho
   rw[hy t ht]
   apply kcb _ ho
   rw[kcy (he t ht)]
   exact hreg t ht
 · intro U inst
   exact kg6 (d:=r 0) (e:=r 1+p*r 2) hi hprice hm hm' hu hl hs hcut U
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW
open scoped Classical
variable{D N F Q J:R}{z:Fin 5→Ω}{G:Root F}
variable{i j k m u s t n:ℕ}
def dZ9(u t s:ℕ):Fin 5→ℕ:= ![u,u,u,t,s]
private theorem kfI(hf:F≠0)(ha:aeval z (pderiv 3 F)≠0)
  (h:dZ2 (dZ9 u t s) z (F*Q) n):
  dZ2 (dZ9 u t s) z Q (n-t):=by
 by_cases hq:Q=0
 · subst Q
   exact dZ2.zero _ _ _
 have hc:baw.baA.f2u (dZ9 u t s) (around z F)≤t:=by
  by_contra! hh
  have h':dZ2 (dZ9 u t s) z F (t+1):=(dZ2.f2s hf).mpr hh
  exact ha ((h'.partial 3).acv (show 0<t+1-t by omega))
 rw[dZ2.f2s (mul_ne_zero hf hq),map_mul,
  baw.baA.f2v _ ((map_ne_zero_iff _ (f2o z)).mpr hf)
   ((map_ne_zero_iff _ (f2o z)).mpr hq)] at h
 rw[dZ2.f2s hq]
 omega
/-- Remove all copies of the divisor at the cheaper first-tag weight before
increasing that weight to apply the ordinary tangent estimate. -/
theorem kdX(hf:F≠0)(ha:aeval z (pderiv 3 F)≠0)(ht:t≤ s)
  (h:dZ2 (dZ9 u t s) z (F^i*Q) n):
  dZ2 (f2t u s) z Q (n-t*i):=by
 induction i generalizing n with
 | zero=>
  rw[pow_zero,one_mul] at h
  rw[Nat.mul_zero,Nat.sub_zero]
  have he:∀l,1*dZ9 u t s l≤f2t u s l:=by
   intro l
   fin_cases l<;>simp[dZ9,f2t,ht]
  simpa only[one_mul] using h.raise 1 he
 | succ i ih=>
  rw[pow_succ',mul_assoc] at h
  exact(ih (kfI hf ha h)).lower (by rw[Nat.mul_succ];omega)
theorem Law.kdZ(p:Law F J N D G)(hz:Regular F J D z)
  (ha:aeval z (pderiv 3 F)≠0)(ht:t≤ s)(hu:s≤u)
  (h:dZ2 (dZ9 u t s) z (F^i*Q) n)
  (hm:t*i+s*j+u*(m-1)<n)
  (hk:degreeOf 2 Q≤k){Q':Polynomial (Root F)}
  (he:vertical F Q=(Polynomial.X-Polynomial.C G)^j*Q')(hj:j≤k)
  (hfact:(j.factorial:Ω)≠0)(r:ℕ):
  kbV (plane F) (residue F D^r*Q'.eval G) (d4o z) (z 1) m:=by
 apply p.visit hz hk he hj hfact _ r
 apply keg hu (ke8 F (ke4 _ (kdX p.prime.ne_zero ha ht h)) j)
 omega
end
section
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
/-- A polynomial representative of a root coefficient inherits its order
directly. There is no product over conjugates in this estimate. -/
theorem kck{f:Polynomial Scalar}{r:AdjoinRoot f}{z:Fin 3→Ω}{u:Ω}
  {m a b d:ℕ}{H B:V₃}(hf:f≠0)(hp:f3k f a b d)
  (hv:kbV f r z u m)
  (heq:AdjoinRoot.of f (khf (Fin 3) Ω H) =
   AdjoinRoot.of f (khf (Fin 3) Ω B)*r):
  H∈afE z m:=by
 refine Gauss.Order.afE (x:=khf (Fin 3) Ω H) ?_ rfl
 intro L _ _ _ χ V hc t ht hz
 have h:Chart χ V t z:=⟨hc,ht,hz⟩
 obtain⟨τ,hτ,he,_⟩:=keW hf χ
 have hs:abn χ V (1:Fin 3→ L):=by
  refine⟨hc,fun _=>one_ne_zero,fun _=>V.one_mem,?_⟩
  intro i
  rw[Pi.one_apply,one_mul]
  exact(h.aN9 i).bound ht (hc _)
 have hw:=hp L χ V 1 hs
 rw[kcJ,Pi.one_apply,kf6,map_one,one_mul] at hw
 obtain⟨h₀,hu,h₂⟩:=hv L χ V t h
 let p:Fin f.natDegree→ L:=fun i=>τ i (AdjoinRoot.root f)
 choose q hq using fun i=>keX V (p i)
 have hq':∀i∈univ,Normal V (p i) (q i):=fun i _=>hq i
 obtain⟨i,_,hn⟩:=kf7 hq' hw (kfz hq' he) (hc u) ht h₀ hu
 have hbase:χ (khf (Fin 3) Ω B)∈V:=by
  have hx:Gauss.Approx V t (coord χ) z:=⟨hc,ht,hz⟩
  have hcomp:χ.comp (khf (Fin 3) Ω)=aeval (coord χ):=by
   ext l:1
   rw[AlgHom.comp_apply,aeval_X]
   rfl
  rw[←AlgHom.comp_apply,hcomp]
  exact(hx.eval B).bound ht (hc _)
 rw[←hτ i,heq,map_mul,hτ i]
 exact(h₂ _ (hτ i) hn).left hbase
variable{D N F Q J:R}{G:Root F}{z:Fin 5→Ω}
variable{i j k m u s t n:ℕ}
/-- Reduce the order condition in the joint layer bound to the identity
between the coefficient cleared in the base ring and the geometric jet. -/
theorem Law.kcj(p:Law F J N D G)(hz:Regular F J D z)
  (ha:aeval z (pderiv 3 F)≠0)(ht:t≤ s)(hu:s≤u)
  (h:dZ2 (dZ9 u t s) z (F^i*Q) n)
  (hm:t*i+s*j+u*(m-1)<n)
  (hk:degreeOf 2 Q≤k){Q':Polynomial (Root F)}
  (he:vertical F Q=(Polynomial.X-Polynomial.C G)^j*Q')(hj:j≤k)
  (hfact:(j.factorial:Ω)≠0){H B:V₃}
  (heq:AdjoinRoot.of (plane F) (khf (Fin 3) Ω H) =
   AdjoinRoot.of (plane F) (khf (Fin 3) Ω B)*Q'.eval G):
  H∈afE (d4o z) m:=by
 have hv:=p.kdZ hz ha ht hu h hm hk he hj hfact 0
 rw[pow_zero,one_mul] at hv
 exact kck p.dZ7.ne_zero (kfi p.free) hv heq
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
variable{D N F Q J:R}{G:Root F}{z:Fin 5→Ω}
variable{i j k m u s t n w δ:ℕ}
/-- A polynomial in the scaled coordinate has a cleared jet of the required
order at every regular point with a nonzero first tag derivative. -/
theorem Law.d4A[Fact (Irreducible (plane F))]
  (p:Law F J N D G)(hz:Regular F J D z)
  (ha:aeval z (pderiv 3 F)≠0)(ht:t≤ s)(hu:s≤u)
  (h:dZ2 (dZ9 u t s) z (F^i*Q) n)
  (hm:t*i+s*j+u*(m-1)<n)
  (hk:degreeOf 2 Q≤k){Q':Polynomial (Root F)}
  (he:vertical F Q=(Polynomial.X-Polynomial.C G)^j*Q')(hj:j≤k)
  (hfact:(j.factorial:Ω)≠0)
  {d a l:V₃}{P:Polynomial V₃}
  (hd:d≠0)(hl:l≠0)(hP:P.natDegree≤j+δ)(hw:2*j≤w)
  (hg:(AdjoinRoot.of (plane F) (η l)^2)⁻¹*AdjoinRoot.of (plane F) (η a/η d)=G)
  (hc:(P.map (algebraMap V₃ Scalar)).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (AdjoinRoot.of (plane F) (η l)^w) *
   (vertical F Q).comp (Polynomial.C ((AdjoinRoot.of (plane F) (η l)^2)⁻¹)*Polynomial.X)):
  aiS.Graph.clear d a δ (Polynomial.hasseDeriv j P)∈afE (d4o z) m:=by
 rw[he] at hc
 refine p.kcj hz ha ht hu h hm hk he hj hfact (B:=d^δ*l^(w-2*j)) ?_
 exact aiS.Graph.kfQ (D:=d) (N:=a) (l:=l) (P:=P)
  (j:=j) (δ:=δ) (w:=w) hd hl hP hw (AdjoinRoot.of (plane F)) (G:=G) (Q:=Q') hg hc
end
end
end
section
open MvPolynomial abk.Geometry Module aiS.Graph
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
/-- One vertical slice, with a common degree cap and a separate point order
and rational price for every residual multiplicity. -/
theorem kd2{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {D N:V₃}{k p:ℕ}{μ:ℚ}{m:ℕ→ℕ}{u s:ℕ→ℚ}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (hD:D≠0)(hc:IsRelPrime D N)
  (P:V →ₗ[Ω] Polynomial V₃)(hp:∀z,(P z).natDegree≤k)
  (a b w:Fin 3→ℕ)(r:ℕ→Fin 3→ℕ)
  (hd:∀x,degreeOf x D≤w x)
  (hn:∀x,degreeOf x N≤degreeOf x D+a x)
  (hb:∀z x i,(P z).coeff i≠0→degreeOf x ((P z).coeff i)+i*a x≤b x)
  (hr:∀j≤k, ∀x,b x-j*a x+(k-j-j)*w x≤r j x)
  (ha:∀j≤k,r j 1<p)
  (he:∀t∈Δ,Z₅ t 4=Z₅ t 3^p)(hy:∀t∈Δ,Y₂ t= ![Z₅ t 3,Z₅ t 0])
  (hreg:∀t∈Δ,aeval (d4o (Z₅ t)) D≠0)
  (hvan:∀j≤k, ∀z,(∀i<j,aiS.Graph.jet D N i (P z)=0)→ ∀t∈Δ,
   aiS.Graph.clear D N (k-j) (Polynomial.hasseDeriv j (P z)) ∈
    afE (d4o (Z₅ t)) (m j))
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hm:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*r j 0)≤u j*m j)
  (hcut:∀j≤k,aiS.aiR (r j 0) ↑(r j 1+p*r j 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  (finrank Ω (LinearMap.range P):ℚ)≤ ∑j∈Finset.range (k+1),
   ticket (r j 0) (r j 1+p*r j 2) (s j):=by
 refine aiS.Graph.filtered hD hc P hp _ ?_
 intro j hj U _ _ _ G hG hz W hW
 refine kd0 (δ:=k-j) (p:=p) (m:=m j) (s:=s j) (u:=u j) hD hc G W ?_ hz hW a b w (r j) hd hn ?_
  (hr j hj) (ha j hj) he hy hreg ?_ hi hprice hm (hm' j hj) (hu j hj) (hl j hj)
  (hs j hj) (hcut j hj)
 · intro y
   obtain⟨z,he'⟩:=hG y
   rw[←he',Nat.add_sub_of_le hj]
   exact hp z
 · intro y x i _
   obtain⟨z,he'⟩:=hG y
   rw[←he']
   exact hb _ _ _
 · intro y t ht
   obtain⟨z,he'⟩:=hG y
   rw[←he']
   exact hvan j hj z (by rw[he'];exact hz y) t ht
end
section
section
open Gauss MvPolynomial abk.Geometry Module aiS.Graph
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
namespace ahl
/-- Clear once at the smaller of the two available vertical degrees. -/
def d4p(d w j δ:ℕ):=min w (d+j+δ)
def width(d w j δ:ℕ):=min (w-2*j+(δ-j)) (d-j+2*δ)
theorem kcl{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w):
  2*j≤d4p d w j δ∧d4p d w j δ-2*j+(δ-j)≤width d w j δ:=by
 unfold d4p width
 omega
def increment(a b:ℕ):Fin 3→ℕ:= ![9,2*a,2*b]
def divisor(a b:ℕ):Fin 3→ℕ:= ![4,a,b]
def af6(d w A B a b:ℕ):Fin 3→ℕ:= ![d+4*w,A+a*w,B+b*w]
theorem size{d w j δ:ℕ}(hj:j≤d)(hw:2*j≤w)(A B a b:ℕ)(x:Fin 3):
  af6 d (d4p d w j δ) A B a b x-j*increment a b x+(δ-j)*divisor a b x ≤
   af6 (d-j) (width d w j δ) A B a b x:=by
 obtain⟨hle,hwid⟩:=kcl (δ:=δ) hj hw
 have one (n:ℕ):
   n*d4p d w j δ+(δ-j)*n≤j*(2*n)+n*width d w j δ:=by
  have hm:=Nat.mul_le_mul_left n hwid
  rw[Nat.mul_add,Nat.mul_sub] at hm
  have hs:=Nat.mul_le_mul_left n hle
  rw[mul_comm (δ-j),show j*(2*n)=n*(2*j) by ring]
  omega
 fin_cases x
 · simp[af6,increment,divisor]
   omega
 · simp[af6,increment,divisor]
   have hone:=one a
   have:=Nat.mul_le_mul_left a hle
   rw[show a*(2*j)=j*(2*a) by ring] at this
   omega
 · simp[af6,increment,divisor]
   have hone:=one b
   have:=Nat.mul_le_mul_left b hle
   rw[show b*(2*j)=j*(2*b) by ring] at this
   omega
/-- The two tag coordinates use a single base-p expansion. -/
theorem kcA{A B p:ℕ}(ha:A<p)(x:ℕ)(hb:B<x):
  A+p*B<p*x:=by
 have h:p*(B+1)≤p*x:=Nat.mul_le_mul_left p hb
 rw[Nat.mul_add,mul_one] at h
 omega
theorem agd{n τ C j k m cut:ℕ}(hc:0<C)
  (ht:n<τ*m+C*j)(hk:τ*cut+C*k≤n)(hj:j≤k):
  C*(k-j)<τ*(m-cut):=by
 rw[Nat.mul_sub,Nat.mul_sub]
 have hh:=Nat.mul_le_mul_left C hj
 omega
end ahl
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
section
namespace ahl
variable{L T:V₃}{Q F:R}{d w A B a b j δ U k:ℕ}
def atom(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ):=
 MvPolynomial.X 0^e 0*T^e 1*MvPolynomial.X 1^e 3*MvPolynomial.X 2^e 4*L^(U-(e 1+2*e 2))
def project(L T:V₃)(U:ℕ):R →ₗ[Ω] Polynomial V₃:=
 (MvPolynomial.basisMonomials (Fin 5) Ω).constr Ω fun e=>
  Polynomial.C (atom L T U e)*Polynomial.X^(e 2)
theorem keP(L T:V₃)(U:ℕ)(e:Fin 5 →₀ ℕ)(c:Ω):
  project L T U (monomial e c) =
   Polynomial.C (C c*atom L T U e)*Polynomial.X^(e 2):=by
 have he:monomial e c=c•(monomial e 1:R):=by
  rw[smul_monomial,smul_eq_mul,mul_one]
 have h:project L T U (monomial e 1)=Polynomial.C (atom L T U e)*Polynomial.X^(e 2):=by
  simpa only[project,coe_basisMonomials] using
   (MvPolynomial.basisMonomials (Fin 5) Ω).constr_basis Ω
    (fun e=>Polynomial.C (atom L T U e)*Polynomial.X^(e 2)) e
 rw[he,map_smul,h,Algebra.smul_def,map_mul,mul_assoc]
 rfl
theorem d4y(L T:V₃)(U:ℕ)(Q:R):
  (project L T U Q).natDegree≤degreeOf 2 Q:=by
 rw[Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro n hn
 conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 refine sum_eq_zero fun e he=> ?_
 rw[keP,Polynomial.coeff_C_mul_X_pow]
 have h:e 2<n:=lt_of_le_of_lt (monomial_le_degreeOf 2 he) hn
 split<;>first | rfl | omega
def kg8(a b:ℕ):Fin 3→ℕ:= ![5,a,b]
theorem kb2{e:Fin 5 →₀ ℕ}(c:Ω)(x:Fin 3)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤kg8 a b x)
  (he:e 0+e 1+e 2≤d)(hw:e 1+2*e 2≤U)(ha:e 3≤A)(hb:e 4≤B):
  degreeOf x (C c*atom L T U e)+e 2*increment a b x≤af6 d U A B a b x:=by
 unfold atom
 refine(Nat.add_le_add ((degreeOf_mul_le x _ _).trans (Nat.add_le_add (degreeOf_C _ _).le
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
   ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
    (degreeOf_pow_le _ _ _) ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (ht x)))))
    (degreeOf_pow_le _ _ _))) (degreeOf_pow_le _ _ _)))
    ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hl x))))))) (le_refl _)).trans ?_
 · have hmul (n:ℕ):e 1*n+(U-(e 1+2*e 2))*n+e 2*(2*n)=n*U:=by
    rw[show e 2*(2*n)=(2*e 2)*n by ring,←Nat.add_mul,←Nat.add_mul,
     show e 1+(U-(e 1+2*e 2))+2*e 2=U by omega,mul_comm]
   have h₁:=hmul a
   have h₂:=hmul b
   fin_cases x<;>simp[degreeOf_X,divisor,kg8,increment,af6]<;>omega
theorem d4x(hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hl:∀x,degreeOf x L≤divisor a b x)(ht:∀x,degreeOf x T≤kg8 a b x)
  (x:Fin 3)(n:ℕ)
  (hn:(project L T (d4p d w j δ) Q).coeff n≠0):
  degreeOf x ((project L T (d4p d w j δ) Q).coeff n)+n*increment a b x ≤
   af6 d (d4p d w j δ) A B a b x:=by
 let U:=d4p d w j δ
 have formula:(project L T U Q).coeff n =
   ∑e∈Q.support,(project L T U (monomial e (Q.coeff e))).coeff n:=by
  conv_lhs=>rw[as_sum Q,map_sum,Polynomial.finsetSum_coeff]
 rw[formula] at hn ⊢
 have hterm (e:Fin 5 →₀ ℕ) (he:e∈Q.support):
   degreeOf x (C (Q.coeff e)*atom L T U e)+e 2*increment a b x≤af6 d U A B a b x:=by
  obtain⟨h₁,h₂,h₃,h₄⟩:=hq e he
  have hz:=(monomial_le_degreeOf 2 he).trans hk
  exact kb2 _ _ hl ht h₁ (le_min h₂ (by omega)) h₃ h₄
 obtain⟨e,he,he'⟩:=Finset.exists_ne_zero_of_sum_ne_zero hn
 rw[keP,Polynomial.coeff_C_mul_X_pow] at he'
 have hz:n=e 2:=by split at he'<;>first | contradiction | omega
 have hm:n*increment a b x≤af6 d U A B a b x:=by
  rw[hz]
  exact le_trans (Nat.le_add_left _ _) (hterm _ he)
 refine(Nat.le_sub_iff_add_le hm).mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
 intro f hf
 rw[keP,Polynomial.coeff_C_mul_X_pow]
 split
 · have h:f 2=n:=by omega
   have h':=hterm f hf
   rw[h] at h'
   exact Nat.le_sub_of_add_le h'
 simp
end ahl
end
section
namespace ahl
variable{F Q:R}{L T:V₃}{d w A B j δ U:ℕ}
def kdP(F:R):V₃ →+* Root F:=(AdjoinRoot.of (plane F)).comp η
theorem kdQ[Fact (Irreducible (plane F))](hl:L≠0):kdP F L≠0:=by
 exact(map_ne_zero_iff (AdjoinRoot.of (plane F)) (AdjoinRoot.of (plane F)).injective).mpr
  ((map_ne_zero_iff η (IsFractionRing.injective V₃ Scalar)).mpr hl)
theorem kho(F:R)(i:Fin 5):
  vertical F (MvPolynomial.X i)= ![Polynomial.C (kdP F (MvPolynomial.X 0)),Polynomial.C (AdjoinRoot.root (plane F)),
   Polynomial.X,Polynomial.C (kdP F (MvPolynomial.X 1)),Polynomial.C (kdP F (MvPolynomial.X 2))] i:=by
 by_cases hi:i=2
 · subst i
   change (unpack 2 (MvPolynomial.X 2)).map (residue F)=Polynomial.X
   rw[unpack,aeval_X,if_pos rfl,Polynomial.map_X]
 rw[bcm _ (degreeOf_X_of_ne (Ne.symm hi))]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (MvPolynomial.X i)))=_
 rw[kfh]
 fin_cases i<;>first | rfl | exact False.elim (hi rfl)
theorem khm(F:R)(c:Ω):
  vertical F (C c)=Polynomial.C (kdP F (C c)):=by
 rw[bcm _ (degreeOf_C ..)]
 change Polynomial.C (AdjoinRoot.mk (plane F) (plane (algebraMap Ω R c)))=_
 rw[plane.commutes]
 change Polynomial.C (AdjoinRoot.of (plane F) (algebraMap Ω Scalar c))=_
 rw[IsScalarTower.algebraMap_apply Ω V₃ Scalar]
 rfl
theorem khn(F:R)(e:Fin 5 →₀ ℕ)(c:Ω):
  vertical F (monomial e c) =
   Polynomial.C (kdP F (C c)*kdP F (MvPolynomial.X 0)^e 0*AdjoinRoot.root (plane F)^e 1 *
    kdP F (MvPolynomial.X 1)^e 3*kdP F (MvPolynomial.X 2)^e 4)*Polynomial.X^e 2:=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Fin.prod_univ_five]
 simp only[map_mul,map_pow,kho,khm,Matrix.cons_val_zero,
  Matrix.cons_val_one,Matrix.cons_val,Matrix.cons_val_succ]
 ring
private theorem kfP{E:Type} [Field E](l t y:E)(hl:l≠0)(h:l*y=t)
  (r s:ℕ)(hs:r+2*s≤U):
  t^r*l^(U-(r+2*s))=l^U*y^r*((l^2)⁻¹)^s:=by
 have hh:l^U=l^(U-(r+2*s))*l^r*(l^2)^s:=by
  rw[←pow_mul,←pow_add,←pow_add,show U-(r+2*s)+r+2*s=U by omega]
 have hn:=pow_ne_zero s (pow_ne_zero 2 hl)
 rw[←h,hh,mul_pow,inv_pow]
 field_simp
theorem kfB[Fact (Irreducible (plane F))]
  (e:Fin 5 →₀ ℕ)(c:Ω)(hl:L≠0)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F T)
  (hu:e 1+2*e 2≤U):
  ((project L T U (monomial e c)).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (kdP F L^U) *
   (vertical F (monomial e c)).comp (Polynomial.C ((kdP F L^2)⁻¹)*Polynomial.X):=by
 rw[keP,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
  Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,khn,
  Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp]
 change Polynomial.C (kdP F (C c*atom L T U e))*Polynomial.X^(e 2)=_
 have key:=kfP _ _ _ (kdQ hl) hr (e 1) (e 2) hu
 rw[atom]
 simp only[map_mul,map_pow,mul_pow]
 have h:=congrArg (Polynomial.C:Root F →+* Polynomial (Root F)) key
 simp only[map_mul,map_pow] at h
 linear_combination Polynomial.C (kdP F (C c))*Polynomial.C (kdP F (MvPolynomial.X 0))^e 0 *
  Polynomial.C (kdP F (MvPolynomial.X 1))^e 3*Polynomial.C (kdP F (MvPolynomial.X 2))^e 4*Polynomial.X^e 2*h
theorem d4z[Fact (Irreducible (plane F))]
  (hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)(hl:L≠0)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F T):
  ((project L T (d4p d w j δ) Q).map η).map (AdjoinRoot.of (plane F)) =
   Polynomial.C (kdP F L^d4p d w j δ) *
   (vertical F Q).comp (Polynomial.C ((kdP F L^2)⁻¹)*Polynomial.X):=by
 rw[as_sum Q,map_sum,Polynomial.map_sum,Polynomial.map_sum,map_sum,Polynomial.sum_comp,Finset.mul_sum]
 refine Finset.sum_congr rfl fun e he=>kfB e _ hl hr ?_
 have h:=(hq e he).1
 have hz:=(monomial_le_degreeOf 2 he).trans hk
 exact le_min (hq e he).2.1 (by omega)
end ahl
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace ahl
variable{F Q:R}{L T U W:V₃}{a b:ℕ}
def pull:R →ₐ[Ω] V₃:=
 aeval ![MvPolynomial.X 0,0,0,MvPolynomial.X 1,MvPolynomial.X 2]
lemma kfD(h₁:degreeOf 1 Q=0)(h₂:degreeOf 2 Q=0):
  rename kb3 (pull Q)=Q:=by
 apply MvPolynomial.hom_congr_vars (f₁:=((rename kb3).comp pull).toRingHom)
  (f₂:=RingHom.id R) (p₁:=Q) _ _ rfl
 · ext c:1
   exact((rename kb3).comp pull).commutes c
 intro i hi _
 have hi':=mem_vars_iff_degreeOf_ne_zero.mp hi
 change rename kb3 (pull (MvPolynomial.X i))=MvPolynomial.X i
 rw[pull,aeval_X]
 fin_cases i
 · exact rename_X _ 0
 · exact(hi' h₁).elim
 · exact(hi' h₂).elim
 · exact rename_X _ 1
 exact rename_X _ 2
theorem kgs(h:d4n Q 5 1 a b):
  ∃L T:V₃,Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T ∧
   (∀x,degreeOf x L≤divisor a b x)∧(∀x,degreeOf x T≤kg8 a b x):=by
 let f:=unpack 1 Q
 let v:=fun i=>pull (f.coeff i)
 have hv (i):rename kb3 (v i)=f.coeff i:=
  kfD (bcf ..) (Nat.eq_zero_of_le_zero ((h.khg (i:=i)).bound.trans (by omega)))
 have hx:f.natDegree≤1:=(bcg ..).trans
  (degreeOf_le_iff.mpr fun e he=>by have:=(h e he).2.1;omega)
 have dim (i:ℕ) (x:Fin 3):degreeOf x (v i)≤(![5-i,a,b]:Fin 3→ℕ) x:=by
  rw[←degreeOf_rename_of_injective aEo,hv,degreeOf_le_iff]
  intro e he
  obtain⟨hd,_,ha,hb⟩:=h.khg (i:=i) e he
  fin_cases x
  · change e 0≤5-i
    omega
  · exact ha
  exact hb
 refine⟨v 1,v 0,?_,dim 1,dim 0⟩
 have hp:=congrArg (Polynomial.eval (MvPolynomial.X (1:Fin 5):R))
  (Polynomial.eq_X_add_C_of_natDegree_le_one hx)
 rw[hv,hv]
 simpa only[f,khh,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
  Polynomial.eval_X] using hp
lemma kfM(F:R)(v:V₃):
  residue F (rename kb3 v)=kdP F v:=by
 induction v using MvPolynomial.induction_on with
 | C c=>
  rw[rename_C]
  exact Polynomial.C_injective (by rw[←bcm _ (degreeOf_C ..),khm])
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg]
 | mul_X f i hf=>
  rw[map_mul,map_mul,hf,map_mul,rename_X]
  congr 1
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X _))=_
  rw[kfh]
  fin_cases i<;>rfl
lemma aCd(z:Fin 5→Ω)(v:V₃):
  aeval z (rename kb3 v)=aeval (d4o z) v:=by
 have h:(aeval z).comp (rename (R:=Ω) kb3)=aeval (d4o z):=by
  ext i:1
  rw[AlgHom.comp_apply,rename_X,aeval_X,aeval_X]
  fin_cases i<;>rfl
 exact DFunLike.congr_fun h v
lemma kfe(v:V₃):pderiv 1 (rename kb3 v)=0:=by
 induction v using MvPolynomial.induction_on with
 | C c=>rw[rename_C,pderiv_C]
 | add f g hf hg=>rw[map_add,map_add,hf,hg,add_zero]
 | mul_X f i hf=>
  have h:kb3 i≠1:=by fin_cases i<;>decide
  rw[map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne h,zero_mul,mul_zero,add_zero]
lemma kb4(h:Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  pderiv 1 Q=rename kb3 L:=by
 rw[h,map_add,pderiv_mul,pderiv_X_self,kfe,kfe]
 ring
lemma kc5(hp:F∣Q)(h:Q=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  kdP F L*AdjoinRoot.root (plane F)=kdP F (-T):=by
 have he:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 have hh:=map_dvd (residue F) hp
 rw[he,zero_dvd_iff,h,map_add,map_mul,kfM,kfM] at hh
 rw[map_neg]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[kfh]
  rfl
 exact eq_neg_of_add_eq_zero_left (by rw[←hx];exact hh)
end ahl
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Flow baE
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace ahl
variable{F:R}{H:Raw}{G:Root F}{L T U W:V₃}{a b:ℕ}
/-- If the lifted plane is L Y₁ + T, its coefficient derivative is U Y₁ + W. -/
def abE(L T U W:V₃):=
 T*L*U+T*L*pderiv 0 T-W*L^2-T^2*pderiv 0 L
lemma kcR(ht:∀x,degreeOf x T≤kg8 a b x)(x:Fin 3):
  degreeOf x (pderiv 0 T)≤divisor a b x:=by
 fin_cases x
 · have h:degreeOf 0 T≤5:=ht 0
   exact(degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_le_sub_right h 1)
 · exact(bb0 1 0 T).trans (ht 1)
 exact(bb0 2 0 T).trans (ht 2)
theorem keY(hl:∀x,degreeOf x L≤divisor a b x)
  (ht:∀x,degreeOf x T≤kg8 a b x)
  (hu:∀x,degreeOf x U≤divisor a b x)(hw:∀x,degreeOf x W≤kg8 a b x)(x:Fin 3):
  degreeOf x (abE L T U W)≤degreeOf x L+increment a b x:=by
 have key:kg8 a b x+divisor a b x=increment a b x:=by
  fin_cases x<;>simp[divisor,kg8,increment,two_mul]
 have hmid (v:V₃) (hv:degreeOf x v≤divisor a b x):
   degreeOf x (T*L*v)≤degreeOf x L+increment a b x:=by
  have hh:=degreeOf_mul_le x T L
  have:=ht x
  exact(degreeOf_mul_le x _ _).trans (by omega)
 refine(degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le
  ((degreeOf_add_le _ _ _).trans (max_le (hmid _ (hu x)) (hmid _ (kcR ht x)))) ?_)) ?_)
 · have h₀:=hl x
   have h₁:=hw x
   have h₂:=degreeOf_pow_le x L 2
   exact(degreeOf_mul_le x _ _).trans (by omega)
 · by_cases h:degreeOf 0 L=0
   · have hz:pderiv 0 L=0:=
      pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
     simp[hz]
   have h₀:=ht x
   have h₁:=degreeOf_pow_le x T 2
   have h₂:=bb0 x 0 L
   have h₃:=degreeOf_pderiv_le_sub_one 0 L
   refine(degreeOf_mul_le x _ _).trans ?_
   fin_cases x<;>simp[kg8,increment] at h₀ h₁ h₂ ⊢<;>omega
lemma kb7(h:bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 T):
  dZ5 H=rename kb3 (2*L):=by
 have he:dZ5 H=2*pderiv 1 (bb4 H):=by
  rw[dZ5,Flow.slope,map_mul,map_ofNat,bb4,pderiv_map]
 rw[he,kb4 h,map_mul,map_ofNat]
theorem keZ[Fact (Irreducible (plane F))]
  (h:bb4 H=rename kb3 L*MvPolynomial.X 1+rename kb3 T)
  (h':bb4 (kff H)=rename kb3 U*MvPolynomial.X 1+rename kb3 W)
  (hr:kdP F L*AdjoinRoot.root (plane F)=kdP F (-T)):
  kdP F (abE L T U W)= -(kdP F L^2*residue F (d0l H)):=by
 have hd:d0l H=bb4 (kff H)+MvPolynomial.X 1*pderiv 0 (bb4 H):=by
  rw[d0l,aaE,map_add,map_mul,show bb4 (MvPolynomial.X 1)=MvPolynomial.X 1 from map_X ..,
   bb4,pderiv_map]
 have hx:residue F (MvPolynomial.X 1)=AdjoinRoot.root (plane F):=by
  change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1))=_
  rw[kfh]
  rfl
 have d₀ (v:V₃):pderiv 0 (rename kb3 v)=rename kb3 (pderiv 0 v):=
  pderiv_rename aEo 0 v
 rw[hd,h',h,map_add (pderiv 0),pderiv_mul,d₀,d₀,pderiv_X_of_ne (by decide:(1:Fin 5)≠0)]
 rw[map_neg] at hr
 have he:kdP F T= -(kdP F L*AdjoinRoot.root (plane F)):=by rw[hr,neg_neg]
 simp only[abE,map_mul,map_pow,map_sub,map_add,map_zero,kfM,hx,he]
 ring
structure Data(F:R) [Fact (Irreducible (plane F))] (H:Raw) (G:Root F) (a b:ℕ) (L T den num:V₃):Prop where
 aGe:L≠0
 akE:den≠0
 cop:IsRelPrime den num
 root:kdP F L*AdjoinRoot.root (plane F)=kdP F T
 graph:(kdP F L^2)⁻¹*AdjoinRoot.of (plane F) (η num/η den)=G
 regular:∀z,Regular F (dZ8 H) (dZ5 H) z→aeval (d4o z) den≠0
 d4v:∀x,degreeOf x L≤divisor a b x
 d4F:∀x,degreeOf x T≤kg8 a b x
 d4q:∀x,degreeOf x den≤divisor a b x
 d4w:∀x,degreeOf x num≤degreeOf x den+increment a b x
theorem kfF[Fact (Irreducible (plane F))]
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(hf:F∣bb4 H)(hh:Flow.ajh H 5 1 a b):
  ∃L T den num:V₃,Data F H G a b L T den num:=by
 obtain⟨L,T,h,hl,ht⟩:=kgs (kcT hh)
 have h':Flow.ajh (kff H) 5 1 a b:=fun e he=>hh e (kgD _ he)
 obtain⟨U,W,hs,hu,hw⟩:=kgs (kcT h')
 have hr:=kc5 hf h
 have hn:=keZ h hs hr
 have hb:=kb7 h
 have hd:=law.kb8
 rw[hb,kfM] at hd
 have hm:(2:V₃)*L≠0:=by intro hz;rw[hz,map_zero] at hd;contradiction
 have hL:=right_ne_zero_of_mul hm
 have ad4:=keY hl ht hu hw
 obtain⟨den,num,g,hcop,hden,hN⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hm (abE L T U W)
 have hgd:g*den≠0:=by rwa[hden]
 have hg:=left_ne_zero_of_mul hgd
 have hde:=right_ne_zero_of_mul hgd
 have hhg (x:Fin 3):degreeOf x g+degreeOf x den=degreeOf x L:=by
  rw[←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
   show(2:V₃)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 refine⟨L,-T,den,num,hL,hde,hcop,hr,?_,?_,hl,fun x=>by rw[degreeOf_neg];exact ht x,?_,?_⟩
 · have hbal:=law.balance.equation
   rw[hb,kfM] at hbal
   have h₀:kdP F L≠0:=kdQ hL
   have h₁:kdP F den≠0:=kdQ hde
   have h₂:kdP F g≠0:=kdQ hg
   rw[map_div₀]
   change (kdP F L^2)⁻¹*(kdP F num/kdP F den)=G
   apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
   apply mul_left_cancel₀ h₂
   rw[←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
   ring
 · intro z hz
   have hactive:=hz.active
   rw[hb,aCd,←hden,map_mul] at hactive
   exact right_ne_zero_of_mul hactive
 · intro x
   have:=hhg x
   have:=hl x
   omega
 intro x
 by_cases he:num=0
 · simp[he]
 have hh':=ad4 x
 rw[←hN,degreeOf_mul_eq hg he] at hh'
 have:=hhg x
 omega
end ahl
end
end
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.ahl
open Gauss Polynomial abk.Geometry baw.baA
open MvPolynomial (degreeOf)
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
private lemma khi{E:Type} [Field E]{j:ℕ}{v t a b g:E}{Q H:Polynomial E}
  (hv:v≠0)(ht:t≠0)(he:a*t*g=b)
  (hp:C v*Q.comp (C t⁻¹*Polynomial.X)=(C a*Polynomial.X-C b)^j*H):
  (Polynomial.X-C g)^j∣Q:=by
 have h:=congrArg (fun p:Polynomial E=>p.comp (C t*Polynomial.X)) hp
 have hl:C a*(C t*Polynomial.X)-C b=C (a*t)*(Polynomial.X-C g):=by
  rw[←he,map_mul,map_mul]
  ring
 have hm:C t⁻¹*(C t*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
 rw[mul_comp,C_comp,comp_assoc,mul_comp,C_comp,X_comp,hm,comp_X,
  mul_comp,pow_comp,sub_comp,mul_comp,C_comp,X_comp,C_comp,hl,mul_pow] at h
 refine⟨C v⁻¹*C (a*t)^j*H.comp (C t*Polynomial.X),?_⟩
 have hn:C v≠0:=(map_ne_zero_iff _ C_injective).mpr hv
 apply mul_left_cancel₀ hn
 rw[h]
 have hc:C v*C v⁻¹=(1:Polynomial E):=by rw[←map_mul,mul_inv_cancel₀ hv,map_one]
 linear_combination -(Polynomial.X-C g)^j*C (a*t)^j*H.comp (C t*Polynomial.X)*hc
variable{F Q:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B j δ k:ℕ}
theorem Data.divides(g:Data F H G a b L T den num)
  (hq:d4n Q d w A B)(hk:degreeOf 2 Q≤j+δ)
  (hz:∀i<k,aiS.Graph.jet den num i (project L T (d4p d w j δ) Q)=0):
  (Polynomial.X-C G)^k∣vertical F Q:=by
 obtain⟨M,hM⟩:=aiS.Graph.factor (P:=project L T (d4p d w j δ) Q)
  (j:=k) g.akE g.cop hz
 have hp:=d4z hq hk g.aGe g.root
 simp only[hM,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_C,map_X] at hp
 have hl:kdP F L≠0:=kdQ g.aGe
 have hc:kdP F den*kdP F L^2*G=kdP F num:=by
  have hh:=g.graph
  rw[map_div₀] at hh
  change (kdP F L^2)⁻¹*(kdP F num/kdP F den)=G at hh
  rw[←hh,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hl),mul_div_cancel₀ _ (kdQ g.akE)]
 exact khi (pow_ne_zero _ hl) (pow_ne_zero _ hl) hc hp.symm
end ahk.Geo.ahm.ahl
end
noncomputable section
namespace ahk.Geo.ahm
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
namespace ahl
def d4r(d w A B a b k j:ℕ):=af6 (d-j) (width d w j (k-j)) A B a b
def charge(d w A B a b k p:ℕ)(s:ℕ→ℚ):=
 ∑j∈Finset.range (k+1),let r:=d4r d w A B a b k j;
               ticket (r 0) (r 1+p*r 2) (s j)
theorem Data.slice{V:Type} [AddCommGroup V][Module Ω V][Module.Finite Ω V]
  {F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {den num L T:V₃}{p i τ t c n k d w A B a b:ℕ}{μ:ℚ}
  {m:ℕ→ℕ}{u s:ℕ→ℚ}{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(hm:∀j≤k,t*i+c*j+τ*(m j-1)<n)
  (hd:k≤d)(hw:2*k≤w)
  (hfact:∀j≤k,(j.factorial:Ω)≠0)
  (Q:V →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (hon:∀v, ∃q,vertical F q=vertical F (Q v) ∧
   ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) (F^i*q) n)
  (ha:∀j≤k,A+a*width d w j (k-j)<p)
  (he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])
  (hi:Set.InjOn Y₂ (Δ:Set K))(hprice:dQF Y₂ Δ μ)
  (hμ:0≤μ)(hm':∀j≤k,0< m j)
  (hu:∀j≤k,0≤u j)(hl:∀j≤k,u j<1)
  (hs:∀j≤k,μ*((1-(s j)^2)*(d4r d w A B a b k j 0))≤u j*m j)
  (hcut:∀j≤k,let r:=d4r d w A B a b k j;
           aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)):
  let P:=(project L T (min w (d+k))).comp Q
  (finrank Ω (LinearMap.range P):ℚ)≤charge d w A B a b k p s:=by
 let P:=(project L T (min w (d+k))).comp Q
 have hp (v):(P v).natDegree≤k:=(d4y _ _ _ (Q v)).trans (hk v)
 refine kd2 (p:=p) (s:=s) (u:=u) (m:=m) g.akE g.cop P hp (increment a b)
  (af6 d (min w (d+k)) A B a b) (divisor a b) (d4r d w A B a b k)
  g.d4q g.d4w ?_ ?_ ha he hy (fun z hz=>g.regular _ (reg z hz)) ?_
  hi hprice hμ hm' hu hl hs hcut
 · intro v x l
   simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero,Nat.zero_add] using
    d4x (j:=0) (δ:=k) (hq v) (by simpa using hk v) g.d4v g.d4F x l
 · intro j hj x
   have h:=size (δ:=k-j) (hj.trans hd) (by omega:2*j≤w) A B a b x
   rw[d4p,add_assoc d j _,Nat.add_sub_of_le hj] at h
   exact h
 intro j hj v hjets z hz
 have hk':degreeOf 2 (Q v)≤0+k:=by simpa using hk v
 obtain⟨M,hM⟩:=g.divides (j:=0) (δ:=k) (k:=j) (hq v) hk'
  (by simpa only[P,LinearMap.comp_apply,d4p,Nat.add_zero] using hjets)
 have hscale:=d4z (j:=0) (δ:=k) (hq v) hk' g.aGe g.root
 simp only[d4p,Nat.add_zero] at hscale
 obtain⟨q,heq,hwq⟩:=hon v
 rw[←heq] at hscale hM
 exact law.d4A (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
  (le_max_left (degreeOf 2 q) k) hM (hj.trans (le_max_right _ _))
  (hfact j hj) g.akE g.aGe ((hp v).trans (Nat.add_sub_of_le hj).symm.le)
  (le_min (by omega) (by omega):2*j≤ min w (d+k)) g.graph hscale
end ahl
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.ahl
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
section
variable{P:Ideal R}{d w A B d₀ w₀ i j n:ℕ}{F Q J D N:R}{G:Root F}
/- QuinticSpace -/
section
structure baG where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
 dQS:ℕ
 dQT:ℕ
def dRf(F:R)(A B d₀ w₀:ℕ):baG:=
 ⟨bbh F,bbi F,bbf F,bbg F,A,B,d₀,w₀⟩
def allowed(q:baG)(i j:ℕ)(e:kbU):Prop:=
 e 0+e 1+e 2+q.x*i+j≤q.dQS ∧
 e 1+2*e 2+q.y*i+2*j≤q.dQT ∧
 e 3+q.a*i<q.A∧e 4+q.b*i<q.B
def bin(q:baG)(i j:ℕ):System:=
 restrictSupport Ω {e | allowed q i j e}
variable{q:baG}{e:kbU}
theorem bbc:Q∈bin q i j↔ ∀e∈Q.support,allowed q i j e:=by
 rw[bin,mem_restrictSupport_iff]
 exact⟨fun h e he=>h he,fun h _ he=>h _ he⟩
instance kb5 (q:baG) (i j:ℕ):Module.Finite Ω (bin q i j):=by
 have:=(fyC slots Ω q.dQS q.dQT ![q.A,q.B]).2
 apply Submodule.finiteDimensional_of_le (S₂:=ba8 slots Ω q.dQS q.dQT ![q.A,q.B])
 intro Q hQ
 rw[ba8,mem_restrictSupport_iff]
 intro e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=bbc.mp hQ _ he
 refine⟨show e 0+e 1+e 2≤q.dQS by omega,show e 1+2*e 2≤q.dQT by omega,?_⟩
 intro k;fin_cases k
 · exact(Nat.le_add_right (e 3) _).trans h₃.le
 exact(Nat.le_add_right (e 4) _).trans h₄.le
theorem bcv(hn:Q≠0):
  Q∈bin q i j↔wt (fsQ slots) Q+q.x*i+j≤q.dQS ∧
   wt (fsP slots) Q+q.y*i+2*j≤q.dQT ∧
   degreeOf 3 Q+q.a*i<q.A∧degreeOf 4 Q+q.b*i<q.B:=by
 rw[bbc]
 constructor
 · intro h
   have he:=support_nonempty.mpr hn
   obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ he (fsQ slots)
   obtain⟨v,hv,ev⟩:=exists_mem_eq_sup _ he (fsP slots)
   obtain⟨s,hs,es⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 3)
   obtain⟨t,ht,et⟩:=exists_mem_eq_sup _ he (fun e:kbU=>e 4)
   rw[wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
   exact⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
 rintro ⟨hx,hy,ha,hb⟩ e he
 exact⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsQ slots) he) _) _) hx,
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=fsP slots) he) _) _) hy,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem d8c(p:baC P F d):
  F*Q∈bin (dRf F A B d₀ w₀) i j↔Q∈bin (dRf F A B d₀ w₀) (i+1) j:=by
 by_cases h:Q=0
 · simp[h]
 rw[bcv (mul_ne_zero p.prime.ne_zero h),bcv h,wt,wt,
  bcA _ (bcs slots) p.prime.ne_zero h,
  bcA _ (bcr slots) p.prime.ne_zero h,
  degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
 simp only[dRf,bbh,bbf,bbg,wt,Nat.mul_succ]
 have hi:=p.index
 unfold wt at hi
 omega
end
section
variable{q:baG}{e:kbU}{U:System}
/- QuinticSplit -/
section
def bcq(q:baG)(i j:ℕ):System:=
 bin q i 0⊓restrictSupport Ω {e | e 2<j}
instance kdr (q:baG) (i j:ℕ):Module.Finite Ω (bcq q i j):=
 Submodule.finiteDimensional_of_le (show bcq q i j≤bin q i 0 from inf_le_left)
theorem bct(hn:Q≠0)(h:Q∈bcq q i j):degreeOf 2 Q<j:=by
 rw[degreeOf_eq_sup]
 obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e:kbU=>e 2)
 rw[eu]
 exact(mem_restrictSupport_iff Ω).mp h.2 hu
theorem bcp(q:baG)(i j:ℕ)(U:System):
  bcq q i j⊓times (MvPolynomial.X 2^j) U= ⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨h,Q,hQ,rfl⟩
 by_cases hn:MvPolynomial.X 2^j*Q=0
 · exact hn
 have he:=bct hn h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
  degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X,ite_eq_left rfl,mul_one] at he
 omega
theorem kbW:
  allowed q i 0 (e+Finsupp.single 2 j)↔allowed q i j e:=by
 simp[allowed]
 omega
theorem keO(h:allowed q i j e)(c:Ω):monomial e c∈bin q i j:=by
 intro d hd
 have:=support_monomial_subset hd
 rwa[mem_singleton.mp this]
theorem anw(q:baG)(i j:ℕ):
  bcq q i j⊔times (MvPolynomial.X 2^j) (bin q i j)=bin q i 0:=by
 apply le_antisymm
 · refine sup_le inf_le_left ?_
   rintro _ ⟨Q,hQ,rfl⟩
   rw[LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
   apply Submodule.sum_mem
   intro e he
   rw[mul_comm,←monomial_add_single]
   exact keO (kbW.mpr (bbc.mp hQ e he)) _
 intro Q hQ
 rw[as_sum Q]
 apply Submodule.sum_mem
 intro e he
 have ha:=bbc.mp hQ e he
 by_cases hl:e 2<j
 · refine Submodule.mem_sup_left ⟨keO ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
   intro d hd
   rwa[mem_singleton.mp (support_monomial_subset hd)]
 apply Submodule.mem_sup_right
 let e':=e-Finsupp.single 2 j
 have hd:e'+Finsupp.single 2 j=e:=tsub_add_cancel_of_le
  (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
 have h':allowed q i j e':=kbW.mp (by rwa[hd])
 refine⟨_,keO h' (Q.coeff e),?_⟩
 rw[LinearMap.mulLeft_apply,mul_comm,←monomial_add_single,hd]
end
/- QuinticRank -/
section
theorem d4V(p:baC P F d)(hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i:ℕ):
  bbj U F i≤bin (dRf F A B d₀ w₀) i 0:=by
 induction i with
 | zero=>rwa[d4W]
 | succ i ih=>exact fun _ h=>(d8c p).mp (ih (kgx.mp h))
end
end
end
/- IrisRadialMass -/
section
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:baG}{e:kbU}{U:System}
def kbO(q:baG)(i j:ℕ):=
 Shelf (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)×Fin (q.A-q.a*i)×Fin (q.B-q.b*i)
instance (q:baG) (i j:ℕ):Fintype (kbO q i j):=by
 unfold kbO;infer_instance
def toShelf(q:baG)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set kbU)):kbO q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · omega
 omega
def ke1(q:baG)(i j:ℕ)(z:kbO q i j): ↥({e | allowed q i j e}:Set kbU):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤q.dQS∧v+2*w+q.y*i+2*j≤q.dQT ∧
  a+q.a*i<q.A∧b+q.b*i<q.B
 dsimp only at hv hu
 omega
def kf2(q:baG)(i j:ℕ):
  ↥({e | allowed q i j e}:Set kbU) ≃ kbO q i j where
 toFun:=toShelf q i j
 invFun:=ke1 q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem d48(q:baG)(i j:ℕ):
  6*finrank Ω (bin q i j)=baq (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i):=by
 let:=Fintype.ofEquiv _ (kf2 q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (kf2 q i j)]
 unfold kbO
 rw[Fintype.card_prod,kf3,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,bbD]
 ring
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
lemma take_left(S T U:System)(hd:S⊓T= ⊥)(hu:U≤S⊔T):
  ∃Q:U →ₗ[Ω] R, ∀v,Q v∈S∧(v:R)-Q v∈T:=by
 have pick (v:U):∃q:R,q∈S∧(v:R)-q∈T:=by
  obtain⟨q,hq,r,hr,he⟩:=Submodule.mem_sup.mp (hu v.property)
  exact⟨q,hq,by rw[←he,add_sub_cancel_left];exact hr⟩
 choose q hq hr using pick
 have unique (v:U) (r:R) (h:r∈S) (h':(v:R)-r∈T):q v=r:=by
  have hm:q v-r∈S⊓T:=
   ⟨S.sub_mem (hq v) h,by have ha:=T.sub_mem h' (hr v);rw[sub_sub_sub_cancel_left] at ha;exact ha⟩
  rw[hd,Submodule.mem_bot] at hm
  exact sub_eq_zero.mp hm
 have add (x y:U):q (x+y)=q x+q y:=by
  apply unique _ _ (S.add_mem (hq x) (hq y))
  rw[Submodule.coe_add,add_sub_add_comm]
  exact T.add_mem (hr x) (hr y)
 have smul (c:Ω) (x:U):q (c•x)=c•q x:=by
  apply unique _ _ (S.smul_mem c (hq x))
  rw[Submodule.coe_smul_of_tower,←smul_sub]
  exact T.smul_mem c (hr x)
 exact⟨⟨⟨q,add⟩,smul⟩,fun v=>⟨hq v,hr v⟩⟩
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i:ℕ}
theorem Data.kfA(g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  {Q:R}(hq:d4n Q d w A B)(hk:degreeOf 2 Q≤k)
  (hz:project L T (min w (d+k)) Q=0):F∣Q:=by
 have hp:=d4z (j:=0) (δ:=k) hq (by simpa using hk) g.aGe g.root
 simp only[d4p,Nat.add_zero,hz,Polynomial.map_zero] at hp
 have hl:kdP F L≠0:=kdQ g.aGe
 have hc:=(map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
  (pow_ne_zero (min w (d+k)) hl)
 have he:=(mul_eq_zero.mp hp.symm).resolve_left hc
 have eq:=congrArg (fun f:Polynomial (Root F)=>
  f.comp (Polynomial.C (kdP F L^2)*Polynomial.X)) he
 have hm:Polynomial.C ((kdP F L^2)⁻¹) *
   (Polynomial.C (kdP F L^2)*Polynomial.X)=Polynomial.X:=by
  rw[←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hl),map_one,one_mul]
 simp only[Polynomial.comp_assoc,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,
  hm,Polynomial.comp_X,Polynomial.zero_comp] at eq
 exact bcl law.prime law.free law.balance.positive eq
lemma d8j{v q:R}{V:System}(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (h:v-q∈times F V):vertical F v=vertical F q:=by
 obtain⟨r,_,hr⟩:=h
 change F*r=v-q at hr
 have hzero:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
 rw[←sub_eq_zero,←map_sub,←hr,map_mul,bcm _ law.free,hzero,map_zero,zero_mul]
end
section
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{a b d w A B k i j n d₀ w₀:ℕ}
variable{U:System}{P:Ideal R}
theorem Data.d8v(g:Data F H G a b L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (S:System)[Module.Finite Ω S][Module.Finite Ω (bbj U F (i+1))]
  (hs:S≤bbj U F i)
  (Q:S →ₗ[Ω] R)(hq:∀v,d4n (Q v) d w A B)(hk:∀v,degreeOf 2 (Q v)≤k)
  (he:∀v:S,vertical F (v:R)=vertical F (Q v)):
  let φ:=(project L T (min w (d+k))).comp Q
  finrank Ω S≤finrank Ω (bbj U F (i+1))+finrank Ω (LinearMap.range φ):=by
 let φ:=(project L T (min w (d+k))).comp Q
 have hc:(LinearMap.ker φ).map S.subtype≤times F (bbj U F (i+1)):=by
  rintro _ ⟨v,hv,rfl⟩
  have hz:=g.kfA law (hq v) (hk v) (show φ v=0 from hv)
  have hv₀:vertical F (v:R)=0:=by
   obtain⟨r,hr⟩:=hz
   have hf:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
   rw[he,hr,map_mul,bcm _ law.free,hf,map_zero,zero_mul]
  obtain⟨q,hq'⟩:=bcl law.prime law.free law.balance.positive hv₀
  exact⟨q,kgx.mpr (by rw[←hq'];exact hs v.property),hq'.symm⟩
 have hu:=Submodule.finrank_mono hc
 rw[bcx law.prime.ne_zero,←(Submodule.equivMapOfInjective S.subtype
  S.subtype_injective (LinearMap.ker φ)).finrank_eq] at hu
 change _≤_+finrank Ω (LinearMap.range φ)
 rw[←φ.finrank_range_add_finrank_ker,add_comm]
 exact Nat.add_le_add_right hu _
theorem kgv(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hu:U≤bin (dRf F A B d₀ w₀) 0 0)(i j:ℕ)(M:ℚ)
  (ad3:∀(S:System)[Module.Finite Ω S],S≤bbj U F i →
   ∀Q:S →ₗ[Ω] R,(∀v,Q v∈bcq (dRf F A B d₀ w₀) i j) →
   (∀v:S,vertical F (v:R)=vertical F (Q v)) →
   (finrank Ω S:ℚ)≤finrank Ω (bbj U F (i+1))+M):
  let q:=dRf F A B d₀ w₀
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M:=by
 let q:=dRf F A B d₀ w₀
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 let T:=bcq q i j⊔times F V
 let B₀:=bin q i 0
 have hi:=d4V l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (d4V l hu (i+1))
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(d8c l).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔bbj U F i≤B₀:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (anw q i j)) hi
 have h₂:=Submodule.finrank_mono h₁
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T (bbj U F i)
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (bcq q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have h₇:=le_antisymm ((inf_le_inf_left (bcq q i j) h₀).trans_eq
  (bcp _ _ _ _)) bot_le
 let S:=T⊓bbj U F i
 obtain⟨Q,hQ⟩:=take_left _ _ S h₇ inf_le_left
 have h₃:=ad3 S inf_le_right Q (fun v=>(hQ v).1) (fun v=>d8j law (hQ v).2)
 rw[h₇,finrank_bot,add_zero,bcx law.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[bcp,finrank_bot,add_zero,anw,bcx hw] at h₆
 dsimp only[V] at h₅
 rw[bcx hw] at h₅
 have hdim:finrank Ω (bbj U F i)+finrank Ω (bin q (i+1) j) ≤
   finrank Ω S+finrank Ω (bin q i j):=by
  dsimp only[S,T,B₀,V,q] at *
  omega
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr hdim
 simp only[Nat.cast_add] at hr
 change (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   (finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)+M
 linarith only[hr,h₃]
end
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
def baG.depth(q:baG)(i:ℕ):=q.dQS-q.x*i
def baG.agE(q:baG)(i:ℕ):=q.dQT-q.y*i
def baG.left(q:baG)(i:ℕ):=q.A-q.a*i-1
def baG.right(q:baG)(i:ℕ):=q.B-q.b*i-1
def baG.sizes(q:baG)(i k j:ℕ):=
 d4r (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b k j
def aha(q:baG)(i j:ℕ):ℚ:=(finrank Ω (bin q i j):ℚ)-finrank Ω (bin q (i+1) j)
/-- The numerical tests use only the tag and jet dimensions, the two lower
bounds on the tag orders, the common tangent weight and the point price. -/
structure Row(q:baG) (i τ t c n p M:ℕ) (μ:ℚ) where
 k:ℕ
 m:ℕ→ℕ
 u:ℕ→ℚ
 s:ℕ→ℚ
 hd:k≤q.depth i
 hw:2*k≤q.agE i
 hx:∀j≤k,(j.factorial:Ω)≠0
 ht:∀j≤k,t*i+c*j+τ*(m j-1)<n
 ha:∀j≤k,q.sizes i k j 1<p
 hm:∀j≤k,0< m j
 hu:∀j≤k,0≤u j
 hl:∀j≤k,u j<1
 hs:∀j≤k,μ*((1-(s j)^2)*(q.sizes i k j 0))≤u j*m j
 cut:∀j≤k,let r:=q.sizes i k j;
  aiS.aiR (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def Row.pay(r:Row q i τ t c n p M μ):=
 charge (q.depth i) (q.agE i) (q.left i) (q.right i) q.a q.b r.k p r.s
lemma d8a{v:R}(hv:v∈bcq q i (k+1)):
  d4n v (q.depth i) (q.agE i) (q.left i) (q.right i)∧degreeOf 2 v≤k:=by
 constructor
 · intro e he
   obtain⟨h₁,h₂,h₃,h₄⟩:=bbc.mp hv.1 e he
   unfold baG.depth baG.agE baG.left baG.right
   omega
 rw[degreeOf_le_iff]
 intro e he
 exact Nat.le_of_lt_succ ((mem_restrictSupport_iff Ω).mp hv.2 he)
theorem Data.step(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v n)
  (r:Row (dRf F A B d₀ w₀) i τ t c n p Δ.card μ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   aha (dRf F A B d₀ w₀) i (r.k+1)+r.pay:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 refine kgv law l hU i (r.k+1) r.pay ?_
 intro S inst hs Q hq hv
 have hd:=fun v=>(d8a (hq v)).1
 have hk:=fun v=>(d8a (hq v)).2
 have hproj:=g.slice law reg tag ht hc r.ht r.hd r.hw r.hx Q hd hk
  (fun v=>⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs r.cut
 have hker:=Nat.cast_le (α:=ℚ) |>.mpr (g.d8v law S hs Q hd hk hv)
 rw[Nat.cast_add] at hker
 exact hker.trans (add_le_add (le_refl _) hproj)
lemma d4S(law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)(i:ℕ):
  (finrank Ω (bbj U F i):ℚ)-finrank Ω (bbj U F (i+1)) ≤
   aha (dRf F A B d₀ w₀) i 0:=by
 have hfin:=Submodule.finiteDimensional_of_le (d4V l hU (i+1))
 rw[←add_zero (aha _ _ _)]
 refine kgv law l hU i 0 0 ?_
 intro S inst hs Q hq hv
 have hsub:S≤times F (bbj U F (i+1)):=by
  intro f hf
  let v:S:=⟨f,hf⟩
  have h₀:Q v=0:=by
   by_contra hn
   exact Nat.not_lt_zero _ (bct hn (hq v))
  have hh:vertical F f=0:=(hv v).trans (by rw[h₀,map_zero])
  obtain⟨u,hu⟩:=bcl law.prime law.free law.balance.positive hh
  exact⟨u,kgx.mpr (by rw[←hu];exact hs hf),hu.symm⟩
 have h:=Submodule.finrank_mono hsub
 rw[bcx law.prime.ne_zero] at h
 rw[add_zero]
 exact_mod_cast h
end
section
open Gauss MvPolynomial abk.Geometry baw.baA Module Finset
open scoped Classical
theorem bco{i j k l:ℕ}(q:baG)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine bbc.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=bbc.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega
lemma dZM(q:baG)(i j:ℕ):0≤aha q i j:=
 sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (bco q (Nat.le_succ i) le_rfl)))
lemma dQL{q:baG}{i j:ℕ}
  (h:q.dQS<q.x*i+j∨q.dQT<q.y*i+2*j∨q.A≤q.a*i∨q.B≤q.b*i):
  bin q i j= ⊥ := by
 refine le_bot_iff.mp ?_
 intro f hf
 rw[Submodule.mem_bot]
 by_contra hn
 obtain⟨e,he⟩:=support_nonempty.mpr hn
 obtain⟨h₀,h₁,h₂,h₃⟩:=bbc.mp hf e he
 omega
def limit(q:baG)(i:ℕ):=min (q.depth i) (q.agE i/2)
lemma dZL(q:baG)(i k:ℕ)(h:limit q i≤k):aha q i (k+1)=0:=by
 have he:bin q i (k+1)= ⊥ := by
  apply dQL
  unfold limit baG.depth baG.agE at h
  omega
 have he':=le_bot_iff.mp ((bco q (Nat.le_succ i) (le_refl (k+1))).trans_eq he)
 rw[aha,he,he',sub_self]
def aNd(a b n j:ℕ)(x:ℚ):ℚ:=
 if a+b*j≤n∧n<a+b*(j+1) then x else 0
lemma dZH{x:ℚ}(hx:0≤x)(a b n j:ℕ):0≤aNd a b n j x:=by
 unfold aNd
 split<;>first | assumption | exact le_rfl
lemma dZI{x:ℚ}(hx:0≤x)(a b N j:ℕ):
  (∑n∈range N,aNd a b n j x)≤b*x:=by
 unfold aNd
 rw[←sum_filter,sum_const,nsmul_eq_mul]
 refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hx
 have h:=card_le_card (show(range N).filter (fun n=>a+b*j≤n∧n<a+b*(j+1)) ⊆
   Ico (a+b*j) (a+b*(j+1)) from fun n hn=>mem_Ico.mpr (mem_filter.mp hn).2)
 rw[Nat.card_Ico] at h
 rw[Nat.mul_succ] at h ⊢
 omega
def dZz(a b N n:ℕ)(x:ℕ→ℚ):ℚ:= ∑j∈range N,aNd a b n j (x j)
lemma dZB{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b n:ℕ):
  0≤dZz a b N n x:=
 sum_nonneg fun j hj=>dZH (hx j (mem_range.mp hj)) _ _ _ _
lemma dZC{N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)(a b H:ℕ):
  (∑n∈range H,dZz a b N n x)≤b * ∑j∈range N,x j:=by
 unfold dZz
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>dZI (hx j (mem_range.mp hj)) a b H j
lemma dZA{a b n j N:ℕ}{x:ℕ→ℚ}(hx:∀j<N,0≤x j)
  (hj:j<N)(hl:a+b*j≤n)(hu:n<a+b*(j+1)):x j≤dZz a b N n x:=by
 have hh:=single_le_sum (f:=fun t=>aNd a b n t (x t))
  (fun t ht=>dZH (hx t (mem_range.mp ht)) _ _ _ _) (mem_range.mpr hj)
 exact le_trans (by simp[aNd,hl,hu]) hh
def khj(q:baG)(i a c n:ℕ):=
 aNd 0 a n 0 (aha q i 0)+dZz a c (limit q i) n (fun j=>aha q i (j+1))
lemma a4b{q:baG}{i a c n:ℕ}(h:n<a):
  aha q i 0≤khj q i a c n:=by
 unfold khj
 have h₁:=dZB (N:=limit q i) (x:=fun j=>aha q i (j+1))
  (fun _ _=>dZM _ _ _) a c n
 exact le_add_of_le_of_nonneg (by simp[aNd,h]) h₁
lemma hLi{q:baG}{i a c n:ℕ}(hc:0<c)(h:a≤n):
  aha q i (min (limit q i) ((n-a)/c)+1)≤khj q i a c n:=by
 unfold khj
 refine le_add_of_nonneg_of_le (dZH (dZM ..) ..) ?_
 by_cases h₀:limit q i≤(n-a)/c
 · rw[min_eq_left h₀,dZL q i _ le_rfl]
   exact dZB (fun _ _=>dZM _ _ _) _ _ _
 rw[min_eq_right (le_of_not_ge h₀)]
 refine dZA (fun _ _=>dZM _ _ _) (lt_of_not_ge h₀) ?_ ?_
 · have:=Nat.mul_div_le (n-a) c
   omega
 have ha:=Nat.mod_add_div (n-a) c
 have hb:=Nat.mod_lt (n-a) hc
 rw[Nat.mul_succ]
 omega
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
section
def start(i τ t cut:ℕ):=t*i+τ*cut
def residual(q:baG)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1),dZz (start i τ t cut+c*j) τ R₀ n (B j)
structure dQG(q:baG) (i τ t c cut p M R₀:ℕ) (μ:ℚ) (B:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤B j m
 rows:∀n,start i τ t cut≤n→ ∃r:Row q i τ t c (n+1) p M μ,
  r.k=min (limit q i) ((n-start i τ t cut)/c)∧r.pay≤residual q i τ t c cut R₀ n B
variable{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
variable{L T den num:V₃}{d A B i τ t c n p M d₀ w₀ k cut R₀ I₀:ℕ}
variable{μ:ℚ}{q:baG}{U:System}{P:Ideal R}
variable{Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
def aas(q:baG)(i τ t c cut R₀ n:ℕ)(B:ℕ→ℕ→ℚ):=
 khj q i (start i τ t cut) c n+residual q i τ t c cut R₀ n B
theorem Data.level(g:Data F H G (bbf F) (bbg F) L T den num)
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hy:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (hU:U≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀v∈U, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)):
  (finrank Ω U:ℚ)≤ ∑i∈range I₀,aas (dRf F A B d₀ w₀) i τ t c cut R₀ n (b i):=by
 have hs:=le_bot_iff.mp ((d4V l hU I₀).trans_eq hend)
 let rank:=fun i=>(finrank Ω (bbj U F i):ℚ)
 have ht₀:(finrank Ω U:ℚ)= ∑i∈range I₀,(rank i-rank (i+1)):=by
  rw[sum_range_sub']
  unfold rank
  rw[d4W,hs,finrank_bot,Nat.cast_zero,sub_zero]
 rw[ht₀]
 apply sum_le_sum
 intro i hi'
 have pr:=hpay i (mem_range.mp hi')
 unfold aas
 by_cases h:n<start i τ t cut
 · refine(d4S law l hU i).trans (le_add_of_le_of_nonneg (a4b h) ?_)
   exact sum_nonneg fun j hj=>
    dZB (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
 obtain⟨r,hk',hr⟩:=pr.rows n (le_of_not_gt h)
 refine(g.step law l reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
 rw[hk']
 exact hLi hc₀ (le_of_not_gt h)
end
section
def dZJ(q:baG)(i j:ℕ):=(finrank Ω (bin q i j):ℚ)
def volume(q:baG)(i R₀:ℕ)(b:ℕ→ℕ→ℚ):=
 ∑j∈range (limit q i+1), ∑m∈range R₀,b j m
lemma kbX{q:baG}{i τ t c cut p M R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℚ}
  (pr:dQG q i τ t c cut p M R₀ μ b)(H₀:ℕ):
  (∑n∈range H₀,aas q i τ t c cut R₀ n b) ≤
   (start i τ t cut:ℚ)*aha q i 0 +
   c*(∑j∈range (limit q 0),aha q i (j+1))+τ*volume q i R₀ b:=by
 have hlim:limit q i≤limit q 0:=by unfold limit baG.depth baG.agE;omega
 unfold aas khj residual volume
 rw[sum_add_distrib,sum_add_distrib]
 refine add_le_add (add_le_add (dZI (dZM ..) ..) ?_) ?_
 · refine(dZC (x:=fun j=>aha q i (j+1)) (N:=limit q i)
    (fun _ _=>dZM ..) _ _ _).trans ?_
   exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hlim) (fun _ _ _=>dZM ..)) (Nat.cast_nonneg _)
 rw[sum_comm,mul_sum]
 exact sum_le_sum fun j hj=>
  dZC (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
lemma tail_sum(q:baG)(I₀ j:ℕ):
  ∑i∈range I₀,aha q i j≤dZJ q 0 j:=by
 change (∑i∈range I₀,(dZJ q i j-dZJ q (i+1) j))≤_
 rw[sum_range_sub']
 exact sub_le_self _ (Nat.cast_nonneg _)
lemma dZO(q:baG)(I₀:ℕ):
  ∑i∈range I₀,(i:ℚ)*aha q i 0≤ ∑i∈range I₀,dZJ q (i+1) 0:=by
 let f:=fun i=>dZJ q i 0
 have h: ∑i∈range I₀,(i:ℚ)*aha q i 0 =
   ∑i∈range I₀,((i:ℚ)*f i-((i+1:ℕ):ℚ)*f (i+1)+f (i+1)):=by
  apply sum_congr rfl
  intro i _
  change (i:ℚ)*(f i-f (i+1))=_
  push_cast
  ring
 rw[h,sum_add_distrib,sum_range_sub' (fun i=>(i:ℚ)*f i),Nat.cast_zero,zero_mul]
 exact add_le_of_nonpos_left (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
def aav(q:baG)(τ t c cut I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℚ):=
 t*(∑i∈range I₀,dZJ q (i+1) 0)+(τ:ℚ)*cut*dZJ q 0 0 +
 c*(∑j∈range (limit q 0),dZJ q 0 (j+1))+τ * ∑i∈range I₀,volume q i R₀ (b i)
lemma kcg{q:baG}{τ t c cut p M I₀ R₀:ℕ}{μ:ℚ}{b:ℕ→ℕ→ℕ→ℚ}
  (pr:∀i<I₀,dQG q i τ t c cut p M R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀, ∑i∈range I₀,aas q i τ t c cut R₀ n (b i)) ≤
   aav q τ t c cut I₀ R₀ b:=by
 rw[sum_comm]
 refine(sum_le_sum (fun i hi=>kbX (pr i (mem_range.mp hi)) H₀)).trans ?_
 unfold aav start
 simp only[Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
 refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
 · exact mul_le_mul_of_nonneg_left (dZO ..) (Nat.cast_nonneg _)
 · exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
 rw[sum_comm]
 exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _=>tail_sum ..) (Nat.cast_nonneg _)
theorem total{F:R}{H:Flow.Raw}{G:Root F} [Fact (Irreducible (plane F))]
  {d A B τ t c p d₀ w₀ cut R₀ I₀:ℕ}{μ:ℚ}{P:Ideal R}
  {Δ:Finset K}{Z₅:K→Fin 5→Ω}{Y₂:K→Fin 2→Ω}
  (law:Law F (dZ8 H) (d0l H) (dZ5 H) G)(l:baC P F d)(graph:bay P F H)
  (hx:bbh F=5)(hy:bbi F=1)
  (reg:∀z∈Δ,Regular F (dZ8 H) (dZ5 H) (Z₅ z))
  (tag:∀z∈Δ,aeval (Z₅ z) (pderiv 3 F)≠0)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)(he:∀z∈Δ,Z₅ z 4=Z₅ z 3^p)
  (hY:∀z∈Δ,Y₂ z= ![Z₅ z 3,Z₅ z 0])(hi:Set.InjOn Y₂ (Δ:Set K))
  (hprice:dQF Y₂ Δ μ)(hμ:0≤μ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Δ,dZ2 (dZ9 τ t c) (Z₅ z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i))(H₀:ℕ):
  (∑n∈range H₀,(finrank Ω (U n):ℚ))≤aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b:=by
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g⟩:=kfF law graph.dS9 h
 refine le_trans (sum_le_sum ?_) (kcg hpay H₀)
 intro n _
 exact g.level law l reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end
end
end ahk.Geo.ahm.ahl
end
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical Pointwise
open Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{d:ℕ}{F Q J D N:R}{G:Root F}
variable{g:a5j}{s:K}{t Γ:Finset K}{h:ℕ}
variable{H:Raw}
def Smooth(F J D:R)(z:Fin 5→Ω):=
 Regular F J D z∧aeval z (pderiv 3 F)≠0
lemma d0f{μ:ℚ}{X₀:K→Fin 2→Ω}(hc:dQF X₀ t μ)
  (hs:Γ⊆t):dQF X₀ Γ μ:=by
 intro f hf hμ
 exact(sum_le_sum_of_subset_of_nonneg hs (by intros;split<;>norm_num)).trans (hc f hf hμ)
/-- Add the first label derivative to the exceptional equation, so that
removing the plane costs only two pole powers at every other point. -/
theorem keV(q:baC P F d)(p:bay P F H)(h:dQI P)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G)
  (hx:bbh F=5)(hy:bbi F=1)
  (ha:0<bbf F)(ha':bbf F≤11000):
  ∃f:MvPolynomial (Fin 2) Ω,f≠0 ∧
   degreeOf 0 f≤8*(bbf F+bb9*bbg F)∧degreeOf 1 f≤35 ∧
   ∀z:Fin 5→Ω,z 4=z 3^bb9→aeval z F=0→aeval z (dZ8 H)=0 →
    ¬Smooth F (dZ8 H) (dZ5 H) z→f∈afE ![z 3,z 0] 1:=by
 have hn:pderiv 3 F≠0:=by
  apply pderiv_ne_zero_of_natCast_ne_zero
  change (bbf F:Ω)≠0
  rw[Ne,CharP.cast_eq_zero_iff Ω bb9]
  exact fun hz=>(show bbf F<bb9 by unfold bb9;omega).not_ge (Nat.le_of_dvd ha hz)
 have hp:¬ F∣kc8 F (d0l H) (dZ5 H)*pderiv 3 F:=by
  intro hh
  have:=(l.prime.dvd_or_dvd hh).resolve_left (kdb q p h l)
  exact(kfc hn).not_ge (totalDegree_le_of_dvd_of_isDomain this hn)
 have he:=kdp l.kda (kcQ l.free 3)
 have hd:=l.kc9.mul ((kcS l.free).partial 3)
 rw[hx,hy] at hd
 obtain⟨f,hf,hb,ho⟩:=kep l.prime l.free l.balance.positive l.balance.ordered
  he hp hd (by decide)
 have h₁:degreeOf 1 f≤8*bbf F:=(hb 1).trans_eq (by
  simp[gxn,hy];ring)
 have h₂:degreeOf 2 f≤8*bbg F:=(hb 2).trans_eq (by
  simp[gxn,hy];ring)
 obtain⟨h₀,hh,hy'⟩:=kcx hf (h₁.trans_lt (show 8*bbf F<bb9 by unfold bb9;omega))
 refine⟨_,h₀,hh.trans ?_,hy'.trans ((hb 0).trans_eq ?_),?_⟩
 · exact(Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by ring)
 · simp[gxn,hx,hy]
 intro z hz hx' hj he'
 apply kcz hz (ho z hx' ?_)
 rw[map_mul]
 by_cases hreg:Regular F (dZ8 H) (dZ5 H) z
 · exact mul_eq_zero_of_right _ (by by_contra hs;exact he' ⟨hreg,hs⟩)
 exact mul_eq_zero_of_left (kdc p l hx' hj hreg) _
theorem d0c{μ:ℚ}(agx:dQF (pair g s) t μ)
  (hμ:0≤μ)(hr:μ*35≤1/100)
  (hs:Γ⊆t)(q:baC P F d)(p:bay P F H)
  (l:Law F (dZ8 H) (d0l H) (dZ5 H) G)(asH:dQI P)
  (on₀:On g s P Γ)(nz:∀z∈Γ, ¬Smooth F (dZ8 H) (dZ5 H) (point g s z))
  (hx:bbh F=5)(hy:bbi F=1)
  (ha:0<bbf F)(ha':bbf F≤11000)(hb:0<bbg F):
  (Γ.card:ℚ)≤2900*bb9*bbg F:=by
 obtain⟨f,hf,he,hd,hz⟩:=keV q p asH l hx hy ha ha'
 have hc:=kfK (d:=35) (m:=1) (e:=8*(bbf F+bb9*bbg F))
  (u:=1/100) (pair_injective g s).injOn (d0f agx hs) hμ (by decide) (by norm_num)
  (by simpa using hr) hf he hd
  (fun z he=>hz _ (d0g g s z) (on₀ z he F q.mem) (on₀ z he (dZ8 H) p.graph.law) (nz z he))
 have hu:cost (1/100)≤9:=by norm_num[cost]
 have hk:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (show(0:ℚ)≤35 by norm_num))
  (show(0:ℚ)≤8*((bbf F:ℚ)+bb9*bbg F) by positivity)
 have ha₁:(bbf F:ℚ)≤11000:=by exact_mod_cast ha'
 have hb₁:1≤(bbg F:ℚ):=by exact_mod_cast hb
 push_cast at hc
 norm_num[bb9] at hk hc ⊢
 linarith only[hk,hc,ha₁,hb₁]
end ahk.Geo.ahm
end
noncomputable section
namespace ahk.Geo.ahm.ahl
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ t c d₀ w₀ cut R₀ I₀ M:ℕ}{μ:ℚ}
/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (hc₀:0<c)(ht:t≤c)(hc:c≤τ)
  (U:ℕ→ System)(hU:∀n,U n≤bin (dRf F A B d₀ w₀) 0 0)
  (hon:∀n, ∀v∈U n, ∀z∈Γ,dZ2 (dZ9 τ t c) (point g s z) v (n+1))
  (hend:bin (dRf F A B d₀ w₀) I₀ 0= ⊥)(b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ t c cut bb9 M R₀ μ (b i))(H₀:ℕ)
  (hsurplus:aav (dRf F A B d₀ w₀) τ t c cut I₀ R₀ b < ∑n∈range H₀,(finrank Ω (U n):ℚ)):
  Γ.card<M+2900*bb9*bbg F:=by
 obtain⟨G,law⟩:=bbb l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.dZ7⟩
 let ok (z:K):=Smooth F (dZ8 H) (dZ5 H) (point g s z)
 let good:=Γ.filter ok
 let bad:=Γ.filter fun z=> ¬ok z
 have hbad':=d0c hprice hμ hr (show bad⊆Γ from filter_subset _ _) l graph
  law asH (fun z hz=>on₀ z (mem_filter.mp hz).1) (fun z hz=>(mem_filter.mp hz).2) hx hy ha ha' hb
 have hbad:bad.card≤2900*bb9*bbg F:=by exact_mod_cast hbad'
 have hcount:good.card+bad.card=Γ.card:=card_filter_add_card_filter_not ok
 by_contra! hh
 obtain⟨Δ,hsub,hcard⟩:=exists_subset_card_eq (show M≤good.card by omega)
 have hΓ:Δ⊆Γ:=hsub.trans (filter_subset _ _)
 have hok (z:K) (hz:z∈Δ):Smooth F (dZ8 H) (dZ5 H) (point g s z):=
  (mem_filter.mp (hsub hz)).2
 apply hsurplus.not_ge
 exact total (Z₅:=point g s) (Y₂:=pair g s) (p:=bb9) law l graph hx hy
  (fun z hz=>(hok z hz).1) (fun z hz=>(hok z hz).2) hc₀ ht hc (fun z _=>d0g g s z)
  (fun z _=>rfl) (pair_injective g s).injOn (d0f hprice hΓ) hμ U hU
  (fun n v hv z hz=>hon n v hv z (hΓ hz)) hend b (by rw[hcard];exact hpay) H₀
end ahk.Geo.ahm.ahl
end
section
section
section
namespace dRo.dRq
noncomputable section
open Polynomial MvPolynomial Finset
open dRo.dRr (ftm fup ftk ft4 ft6 ftP)
open dZX.dZY (kbT ftH hasse2 kdH kdI kdJ kdL)
open dZW (ke9)
open kbE (Seed kbN Exponent residue)
open scoped Polynomial BigOperators
section LocalHasseY
variable{F:Type} [Field F]
open scoped Classical
def discard(w L q k:ℕ)(ji:ℕ×ℕ):Prop:=
 k<w∨q+k+ji.1<w+L
instance kcU (w L q k:ℕ) (ji:ℕ×ℕ):Decidable (discard w L q k ji):=by
 unfold discard;infer_instance
def kgW(w t u L q k:ℕ):=
 ((((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
  (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)).filter
  (discard w L q k)).card
def kgO(w t u L q k:ℕ):=kca w t u L q k-kgW w t u L q k
/-- The shear rows of a fixed second index are multiples of one binomial row. -/
theorem kf1(q j i y h:ℕ)(hi:i≤y):
  kf0 (F:=F) q j i y h =
   (-1:F)^(y-i)*((y+h-i).choose h:F)*((q-j).choose (y+h-i):F):=by
 have he:=Nat.choose_mul (n:=q-j) (k:=y+h-i) (s:=h) (by omega)
 rw[show y+h-i-h=y-i by omega] at he
 rw[kf0,if_pos hi,mul_assoc,←Nat.cast_mul,←he,Nat.cast_mul]
 ring
/-- If derivatives of order r lose two powers of the local parameter,
only rows of total order below the cutoff need to be eliminated. -/
theorem kdf(w t u L g q k:ℕ):
  let kcB:=((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
   (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)
  ∃v:Fin (kgO w t u L q k)→(kcB→F),
   LinearIndependent F v ∧
   ∀idx:Fin (kgO w t u L q k), ∀r≤g,
    ft6 F (L-2*r) (ft4 F (kdM r
     (∑ji:kcB,v idx ji •
      MvPolynomial.monomial (kdT (q-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
       (Polynomial.monomial (k+ji.1.1+ji.1.2-w) (1:F)))))=0:=by
 classical
 set kcB:=((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
  (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)
 let rows:=kcB.filter (discard w L q k)
 let active (i:ℕ):= ∃ji∈kcB,ji.2=i∧ ¬ discard w L q k ji
 let mat (x:kcB) (z:rows):F:=
  if active z.1.2 then
   if x.1.2=z.1.2 then ((q-x.1.1).choose (z.1.1-z.1.2):F) else 0
  else if x.1=z.1 then 1 else 0
 let Φ:(kcB→F) →ₗ[F] (rows→F):=
  { toFun:=fun c z=> ∑ji:kcB,c ji*mat ji z
    map_add':=fun c1 c2=>by ext z;simp[add_mul,Finset.sum_add_distrib]
    map_smul':=fun s c=>by ext z;simp[mul_assoc,Finset.mul_sum] }
 have hker_dim:kgO w t u L q k≤Module.finrank F (LinearMap.ker Φ):=by
  have hnull:=Φ.finrank_range_add_finrank_ker
  rw[Module.finrank_pi,Fintype.card_coe] at hnull
  have hrg:Module.finrank F (LinearMap.range Φ)≤rows.card:=by
   refine(LinearMap.range Φ).finrank_le.trans ?_
   rw[Module.finrank_pi,Fintype.card_coe]
  change kcB.card-rows.card≤Module.finrank F (LinearMap.ker Φ)
  omega
 let b:=Module.finBasis F (LinearMap.ker Φ)
 let emb:Fin (kgO w t u L q k)→Fin (Module.finrank F (LinearMap.ker Φ)):=Fin.castLE hker_dim
 let v:Fin (kgO w t u L q k)→(kcB→F):=fun idx=>(b (emb idx)).1
 refine⟨v, ?_, ?_⟩
 · have hli1:LinearIndependent F (fun idx:Fin (kgO w t u L q k)=>b (emb idx)):=
    b.linearIndependent.comp emb (Fin.castLE_injective hker_dim)
   exact hli1.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
 · intro idx r hrg
   have hmem:v idx∈LinearMap.ker Φ:=(b (emb idx)).2
   have hΦ0 (z:rows): ∑ji:kcB,v idx ji*mat ji z=0:=
    congrFun (LinearMap.mem_ker.mp hmem) z
   have acv (ji:kcB) (h:¬active ji.1.2):v idx ji=0:=by
    have ht:discard w L q k ji.1:=by
     by_contra hu
     exact h ⟨_,ji.property,rfl,hu⟩
    let z:rows:=⟨ji.1,mem_filter.mpr ⟨ji.2,ht⟩⟩
    have he:=hΦ0 z
    simp only[mat,z,if_neg h] at he
    rw[sum_eq_single ji] at he
    · simpa using he
    · intro x _ hx
      rw[if_neg (fun e=>hx (Subtype.ext e)),mul_zero]
    · simp
   have shear_zero (y h:ℕ) (hh:y+h+q+k<w+L):
     ∑ji:kcB,v idx ji*kf0 (F:=F) q ji.1.1 ji.1.2 y h=0:=by
    let f (ji:kcB):=v idx ji*kf0 (F:=F) q ji.1.1 ji.1.2 y h
    have part (ji:kcB):f ji= ∑i∈range (u+1),if ji.1.2=i then f ji else 0:=by
     have hx:=ji.property
     simp only[kcB,mem_filter,mem_product,mem_range] at hx
     simp[hx.1.2]
    change ∑ji,f ji=0
    conv_lhs=>arg 2;ext i;rw[part i]
    rw[sum_comm]
    apply sum_eq_zero
    intro i hi
    by_cases ht:i≤y
    · by_cases ha:active i
      · obtain⟨z,hz,hzi,hzd⟩:=ha
        have hv:active i:=⟨z,hz,hzi,hzd⟩
        simp only[kcB,mem_filter,mem_product,mem_range] at hz
        unfold discard at hzd
        have hs:(y+h,i)∈rows:=by
         simp only[rows,kcB,mem_filter,mem_product,mem_range,discard]
         omega
        let rr:rows:=⟨_,hs⟩
        have hc:=hΦ0 rr
        let p:F:=(-1)^(y-i)*((y+h-i).choose h:F)
        refine Eq.trans ?_ (show p*(∑ji:kcB,v idx ji*mat ji rr)=0 by rw[hc,mul_zero])
        rw[mul_sum]
        apply sum_congr rfl
        intro ji _
        simp only[mat,rr,if_pos hv,f]
        by_cases he:ji.1.2=i
        · rw[if_pos he,if_pos he,he,kf1 _ _ _ _ _ ht]
          unfold p;ring
        rw[if_neg he,if_neg he,mul_zero,mul_zero]
      · apply sum_eq_zero
        intro ji _
        split
        next he=>
         have hi':¬active ji.1.2:=by rwa[he]
         simp[f,acv ji hi']
        rfl
    · apply sum_eq_zero
      intro ji _
      split
      next he=>simp[f,kf0,he,ht]
      rfl
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro d
   rw[ftP]
   simp only[MvPolynomial.coeff_zero,Pi.zero_apply,Polynomial.coeff_zero]
   split_ifs with hdL
   · let shearL:ftk F →ₗ[F] ftk F:=((ft4 F).restrictScalars F).toLinearMap
     change ((shearL (kdM r (∑ji:kcB,_))).coeff e).coeff d=0
     rw[map_sum,map_sum,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
     by_cases hact:e 0+e 1+e 2+r=q∧d+w+3*r=q+k+e 2+2*(e 0+r)
     · have hyh:=shear_zero (e 2) (e 0+r) (by omega)
       have hterm (ji:kcB):
         ((shearL (kdM r (v idx ji •
          MvPolynomial.monomial (kdT (q-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
           (Polynomial.monomial (k+ji.1.1+ji.1.2-w) (1:F))))).coeff e).coeff d =
         ((e 0+r).choose r:F)*(v idx ji*kf0 (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)):=by
        have hji:=ji.2
        simp only[kcB,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
        rw[map_smul,map_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
        change v idx ji*((ft4 F (kdM r _)).coeff e).coeff d=_
        rw[kcq q ji.1.1 ji.1.2 (k+ji.1.1+ji.1.2-w) r
          hji.2.1 (by omega) e d]
        by_cases hrj:r≤q-ji.1.1
        · by_cases hie:ji.1.2≤e 2
          · rw[if_pos ⟨hact.1,by omega,hie⟩];ring
          · rw[if_neg (fun h=>hie h.2.2),mul_zero]
            simp only[kf0,if_neg hie,mul_zero]
        · have hsc0:kf0 (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)=0:=by
           simp only[kf0]
           split_ifs
           · rw[Nat.choose_eq_zero_of_lt (by omega:q-ji.1.1<e 0+r)];simp
           · rfl
          rw[hsc0,mul_zero,mul_zero,mul_zero,ite_self,mul_zero]
       simp_rw [hterm, ←Finset.mul_sum]
       rw[hyh,mul_zero]
     · apply Finset.sum_eq_zero;intro ji _
       have hji:=ji.2
       simp only[kcB,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
       rw[map_smul,map_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
       change v idx ji*((ft4 F (kdM r _)).coeff e).coeff d=0
       rw[kcq q ji.1.1 ji.1.2 (k+ji.1.1+ji.1.2-w) r
         hji.2.1 (by omega) e d]
       by_cases hrj:r≤q-ji.1.1
       · rw[if_neg (fun hc=>hact ⟨hc.1,by omega⟩),mul_zero]
       · have hsc0:kf0 (F:=F) q ji.1.1 ji.1.2 (e 2) (e 0+r)=0:=by
          simp only[kf0]
          split_ifs
          · rw[Nat.choose_eq_zero_of_lt (by omega:q-ji.1.1<e 0+r)];simp
          · rfl
         rw[hsc0,mul_zero,ite_self,mul_zero]
   · rfl
end LocalHasseY
end
end dRo.dRq
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
section
section
namespace dRo.dRq
noncomputable section
open Polynomial MvPolynomial Finset
open dRo.dRr (ftm fup ftk ft4 ft6 ftP)
open dZX.dZY (kbT ftH hasse2 kdH kdI kdJ kdL)
open dZW (ke9)
open kbE (Seed kbN Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable{F:Type} [Field F]
theorem kg1(i:Fin 2)(B L D g:ℕ)(a b c':F)(hb:b≠0)
  {ι:Type*} [Fintype ι](V:ι→ftk F)
  (hVD:∀m, ∀e∈(V m).support,e 0≤D)
  (hVker:∀m, ∀r≤g,ft6 F (L-2*r) (ft4 F (kdM r (V m)))=0)
  (q:ι→ Polynomial F)
  (polyEntry:(Fin 3 →₀ ℕ)→ℕ→ Polynomial F)
  (hdeg:∀e a,(polyEntry e a).natDegree≤B)
  (Q:kbT F)
  (hQ_coeff:∀e aX,((Q.coeff e).coeff aX)=kcZ i (keF B a b c' (polyEntry e aX)))
  (hQ_eval:∀(R:Type)[CommRing R][Algebra F R](u:R)(y z v:R)(base:Polynomial F →+* R),
   (∀s:F,base (Polynomial.C s)=algebraMap F R s) →
   (∑e∈Q.support, ∑k∈(Q.coeff e).support,
    Polynomial.aeval u (polyEntry e k)*base (Polynomial.monomial k 1)*y^e 0*z^e 1*v^e 2) =
   ∑m:ι,Polynomial.aeval u (q m)*MvPolynomial.eval₂Hom base ![y-u,z,v] (V m)):
  ∀r≤g,
   (MvPolynomial.C (Polynomial.X^(L-2*r)):ftH (kbN F)) ∣
    fuv Polynomial.X (Polynomial.C (residue i a b c')) (kgd i r Q):=by
 classical
 let SF:=kbN F
 letI:Field SF:=inferInstanceAs (Field (kbN F))
 let JR:=ftH SF
 letI:CommRing JR:=inferInstanceAs (CommRing (ftH (kbN F)))
 let inc:F →+* SF:=algebraMap F SF
 let zi:SF:=algebraMap (Seed F) SF (MvPolynomial.X i)
 let u0:SF:=inc b+inc c'*zi
 have hu0:u0≠0:=by
  have hpoly:(MvPolynomial.C b+MvPolynomial.C c'*MvPolynomial.X i:Seed F)≠0:=by
   intro h
   have hv:=congrArg (MvPolynomial.eval (fun _:Fin 2=>(0:F))) h
   simp at hv;exact hb hv
  intro hz
  apply hpoly
  apply IsFractionRing.injective (Seed F) SF
  rw[map_zero];convert hz using 1
  simp only[u0,inc,zi,map_add,map_mul,IsScalarTower.algebraMap_apply F (Seed F) SF,
   MvPolynomial.algebraMap_eq]
 let ratio:SF:= -(inc c')*u0⁻¹
 let invPoly:Polynomial SF:=
  ∑k∈Finset.range (g+1),Polynomial.C (u0⁻¹*ratio^k)*Polynomial.X^k
 have hinv_mod:
   (Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X)*invPoly =
    1-Polynomial.C (ratio^(g+1))*Polynomial.X^(g+1):=by
  have h1:Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X =
    Polynomial.C u0*(1-Polynomial.C ratio*Polynomial.X):=by
   have hmul_u0:Polynomial.C u0*Polynomial.C ratio= -Polynomial.C (inc c'):=by
    rw[←map_mul,show u0*ratio= -(inc c') from by
     dsimp only[ratio];rw[mul_left_comm,mul_inv_cancel₀ hu0,mul_one]]
    rw[map_neg]
   calc Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X
     = Polynomial.C u0-(-Polynomial.C (inc c'))*Polynomial.X:=by ring
    _=Polynomial.C u0-(Polynomial.C u0*Polynomial.C ratio)*Polynomial.X:=by rw[hmul_u0]
    _=Polynomial.C u0*(1-Polynomial.C ratio*Polynomial.X):=by ring
  have h2:invPoly=Polynomial.C u0⁻¹ * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k:=by
   unfold invPoly
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl;intro k _
   rw[map_mul,map_pow,mul_pow];ring
  rw[h1,h2]
  have hgeom:(1-Polynomial.C ratio*Polynomial.X) *
    (∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k) =
    1-(Polynomial.C ratio*Polynomial.X)^(g+1):=by
   calc (1-Polynomial.C ratio*Polynomial.X) * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k
     = (∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k) *
       (1-Polynomial.C ratio*Polynomial.X):=mul_comm _ _
    _=1-(Polynomial.C ratio*Polynomial.X)^(g+1):=geom_sum_mul_neg _ _
  calc Polynomial.C u0*(1-Polynomial.C ratio*Polynomial.X) *
      (Polynomial.C u0⁻¹ * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k)
    = (Polynomial.C u0*Polynomial.C u0⁻¹) *
      ((1-Polynomial.C ratio*Polynomial.X) * ∑k∈Finset.range (g+1),(Polynomial.C ratio*Polynomial.X)^k):=by ring
   _=1*(1-(Polynomial.C ratio*Polynomial.X)^(g+1)):=by
     rw[←map_mul,mul_inv_cancel₀ hu0,map_one,hgeom]
   _=1-Polynomial.C (ratio^(g+1))*Polynomial.X^(g+1):=by
     rw[one_mul,mul_pow, ←map_pow]
 let c0:SF:=residue i a b c'
 have hc0_eq:c0=inc a*zi*u0⁻¹:=by
  unfold c0 residue
  simp only[inc,zi,u0,div_eq_mul_inv]
  rfl
 let cEps:Polynomial SF:=
  (Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X)*invPoly
 have hcEps0:cEps.coeff 0=c0:=by
  simp only[cEps,invPoly,Polynomial.coeff_mul,Finset.Nat.antidiagonal_zero,Finset.sum_singleton,
   Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_zero,
   mul_zero,add_zero,Polynomial.finsetSum_coeff]
  rw[Finset.sum_eq_single 0]
  · simp[hc0_eq,mul_assoc]
  · intro k _ hk;simp[Ne.symm hk]
  · intro h';exact(h' (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim
 let Δ:Polynomial SF:=Polynomial.C c0-cEps
 have hX_dvd_Δ:Polynomial.X∣Δ:=by
  rw[Polynomial.X_dvd_iff,Polynomial.coeff_sub,Polynomial.coeff_C_zero,hcEps0,sub_self]
 let sfToJR:SF →+* JR:=(MvPolynomial.C (R:=Polynomial SF)).comp Polynomial.C
 let liftJR:Polynomial SF →+* Polynomial JR:=Polynomial.mapRingHom sfToJR
 let Y0:JR:=MvPolynomial.C Polynomial.X*MvPolynomial.X 0+MvPolynomial.C (Polynomial.C c0)
 let Y1:JR:=MvPolynomial.C Polynomial.X*MvPolynomial.X 1+MvPolynomial.X 0
 let Y2:JR:=MvPolynomial.C Polynomial.X*MvPolynomial.X 2+MvPolynomial.X 1
 let kfY:Seed F →+* Polynomial SF:=
  MvPolynomial.eval₂Hom (Polynomial.C.comp inc)
   (fun j=>if j=i then Polynomial.C zi+Polynomial.X else Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X j)))
 have hseedShift_coeff (s:Seed F) (r:ℕ):
   (kfY s).coeff r=algebraMap (Seed F) SF (kbD.kfS (R:=F) i r s):=by
  have hcomp:kfY=(Polynomial.mapRingHom (algebraMap (Seed F) SF)).comp (kbD.translation i).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro c
     simp[kfY,kbD.translation,inc,IsScalarTower.algebraMap_apply F (Seed F) SF,
      MvPolynomial.algebraMap_eq]
   · intro j
     simp only[RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      kfY,kbD.translation,MvPolynomial.eval₂Hom_X',MvPolynomial.aeval_X,
      Polynomial.coe_mapRingHom]
     split_ifs with hji
     · subst hji;simp[zi]
     · simp
  rw[hcomp,RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rfl
 let FQ:Polynomial JR:=
  ∑e∈Q.support, ∑k∈(Q.coeff e).support,
   liftJR (kfY ((Q.coeff e).coeff k)) *
    Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2)
 have hFQ_coeff (r:ℕ):
   FQ.coeff r=fuv Polynomial.X (Polynomial.C c0) (kgd i r Q):=by
  rw[show FQ.coeff r= ∑e∈Q.support, ∑k∈(Q.coeff e).support,
    sfToJR ((kfY ((Q.coeff e).coeff k)).coeff r) *
     (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2) from by
   simp only[FQ,Polynomial.finsetSum_coeff,liftJR,Polynomial.coe_mapRingHom]
   apply Finset.sum_congr rfl;intro e _
   apply Finset.sum_congr rfl;intro k _
   rw[Polynomial.coeff_mul_C,Polynomial.coeff_map]]
  conv_rhs=>
   rw[show kgd i r Q= ∑e∈Q.support,MvPolynomial.monomial e
    (∑k∈(Q.coeff e).support,Polynomial.monomial k (kbD.kfS (R:=F) i r ((Q.coeff e).coeff k))) from rfl]
   rw[map_sum]
  apply Finset.sum_congr rfl;intro e _
  rw[kdo,Polynomial.map_sum,map_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro k _
  rw[hseedShift_coeff,Polynomial.map_monomial]
  change MvPolynomial.C (Polynomial.C ((algebraMap (Seed F) SF) ((kbD.kfS i r) ((Q.coeff e).coeff k)))) *
    (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2)=_
  rw[←mul_assoc, ←mul_assoc, ←mul_assoc, ←map_mul MvPolynomial.C,Polynomial.C_mul_monomial,mul_one]
 let linDen:Polynomial SF:=Polynomial.C u0+Polynomial.C (inc c')*Polynomial.X
 have hmod_entry (p:Polynomial F) (hp:p.natDegree≤B):
   Polynomial.X^(g+1) ∣
    kfY (kcZ i (keF B a b c' p)) -
     linDen^B*Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)):=by
  have hshift_eval (q:Polynomial F):
    kfY (kcZ i q)=Polynomial.aeval (Polynomial.C zi+Polynomial.X) (q.map (Polynomial.C.comp inc)):=by
   induction q using Polynomial.induction_on' with
   | add q1 q2 h1 h2=>
    rw[show kcZ i (q1+q2)=kcZ i q1+kcZ i q2 from map_add _ _ _,
     map_add,Polynomial.map_add,map_add,h1,h2]
   | monomial k s=>
    simp[kcZ,kfY,Polynomial.aeval_monomial,Polynomial.map_monomial]
  rw[hshift_eval,keF]
  have hlin_cEps:Polynomial.X^(g+1) ∣
    (Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))-linDen*cEps:=by
   have heq:(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))-linDen*cEps =
     (Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X) *
      (Polynomial.C (ratio^(g+1))*Polynomial.X^(g+1)):=by
    have hmul:linDen*cEps=(Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X) *
      (linDen*invPoly):=by dsimp only[cEps];ring
    rw[hmul,hinv_mod]
    simp only[map_mul];ring
   rw[heq]
   exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hpow_dvd (k:ℕ):
    Polynomial.X^(g+1) ∣
     (Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k-(linDen*cEps)^k:=
   dvd_trans hlin_cEps (sub_dvd_pow_sub_pow _ _ k)
  have hidSF (x:Polynomial SF):algebraMap (Polynomial SF) (Polynomial SF) x=x:=rfl
  have hL:Polynomial.aeval (Polynomial.C zi+Polynomial.X) ((keF B a b c' p).map (Polynomial.C.comp inc)) =
    ∑k∈Finset.range (B+1),
     Polynomial.C (inc (p.coeff k))*(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k *
      linDen^(B-k):=by
   unfold keF
   rw[Polynomial.map_sum,map_sum]
   apply Finset.sum_congr rfl;intro k _
   simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_C,
    Polynomial.map_X,map_mul,map_pow,map_add,Polynomial.aeval_C,Polynomial.aeval_X,
    RingHom.comp_apply,hidSF]
   have hlin_eq:Polynomial.C (inc b)+Polynomial.C (inc c')*(Polynomial.C zi+Polynomial.X)=linDen:=by
    simp only[linDen,u0,map_add,map_mul];ring
   rw[hlin_eq]
  have hR:linDen^B*Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) =
    ∑k∈Finset.range (B+1),
     Polynomial.C (inc (p.coeff k))*(linDen*cEps)^k*linDen^(B-k):=by
   conv_lhs=>rw[Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
   rw[Polynomial.map_sum,map_sum,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro k hk
   rw[Finset.mem_range] at hk
   simp only[Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
    map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,RingHom.comp_apply,hidSF]
   have hBk:linDen^k*linDen^(B-k)=linDen^B:=by rw[←pow_add,Nat.add_sub_cancel' (by omega)]
   have hcEps_pow:cEps^k =
     (Polynomial.C (inc a*zi)+Polynomial.C (inc a)*Polynomial.X)^k*invPoly^k:=mul_pow _ _ k
   rw[←hBk,mul_pow linDen cEps,hcEps_pow];ring
  rw[←keF,hL,hR, ←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _=> ?_
  have:Polynomial.C (inc (p.coeff k))*(Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k*linDen^(B-k) -
    Polynomial.C (inc (p.coeff k))*(linDen*cEps)^k*linDen^(B-k) =
    Polynomial.C (inc (p.coeff k))*linDen^(B-k) *
     ((Polynomial.C (inc a)*(Polynomial.C zi+Polynomial.X))^k-(linDen*cEps)^k):=by ring
  rw[this]
  exact dvd_mul_of_dvd_right (hpow_dvd k) _
 let baseJR:Polynomial F →+* Polynomial JR:=
  Polynomial.C.comp (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
 let F_model:Polynomial JR:=
  liftJR (linDen^B) *
   ∑m:ι,Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) *
    MvPolynomial.eval₂Hom baseJR ![Polynomial.C Y0-liftJR cEps,Polynomial.C Y1,Polynomial.C Y2] (V m)
 have hFQ_mod:Polynomial.X^(g+1)∣FQ-F_model:=by
  let algJR:Algebra F (Polynomial JR):=(Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
  letI:Algebra F (Polynomial JR):=algJR
  have hidJR (x:Polynomial JR):algebraMap (Polynomial JR) (Polynomial JR) x=x:=rfl
  have hbaseF:∀s:F,baseJR (Polynomial.C s)=algebraMap F (Polynomial JR) s:=fun s=>by
   change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C s))) =
    Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))
   rw[Polynomial.map_C]
  have heval:=hQ_eval (Polynomial JR) (liftJR cEps) (Polynomial.C Y0) (Polynomial.C Y1) (Polynomial.C Y2) baseJR hbaseF
  have hFmodel_eq:F_model =
    ∑e∈Q.support, ∑k∈(Q.coeff e).support,
     liftJR (linDen^B*Polynomial.aeval cEps ((polyEntry e k).map (Polynomial.C.comp inc))) *
      Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))*Y0^e 0*Y1^e 1*Y2^e 2):=by
   have hidSF (x:Polynomial SF):algebraMap (Polynomial SF) (Polynomial SF) x=x:=rfl
   have haeval_lift (p:Polynomial F):
     Polynomial.aeval (liftJR cEps) p=liftJR (Polynomial.aeval cEps (p.map (Polynomial.C.comp inc))):=by
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2=>simp[h1,h2]
    | monomial k s=>
     simp only[Polynomial.aeval_monomial,Polynomial.map_monomial,map_mul,map_pow,
      Polynomial.aeval_C,Polynomial.aeval_X,RingHom.comp_apply,hidSF]
     have:algebraMap F (Polynomial JR) s=liftJR (Polynomial.C (inc s)):=by
      change Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))=Polynomial.map sfToJR (Polynomial.C (inc s))
      rw[Polynomial.map_C];rfl
     rw[this]
   have haeval_q (m:ι):
     Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) =
      Polynomial.aeval (liftJR cEps) (q m):=by
    induction q m using Polynomial.induction_on' with
    | add p1 p2 h1 h2=>rw[Polynomial.map_add,map_add,map_add,h1,h2]
    | monomial k s=>
     simp only[Polynomial.map_monomial,Polynomial.aeval_monomial,map_mul,map_pow,
      Polynomial.aeval_C,Polynomial.aeval_X,RingHom.comp_apply,hidJR]
     rfl
   dsimp only[F_model]
   simp_rw [haeval_q, ←heval,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro e _
   apply Finset.sum_congr rfl;intro k _
   rw[haeval_lift,map_mul]
   have hmonk:baseJR (Polynomial.monomial k (1:F)) =
     Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1:SF))):=by
    change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.monomial k (1:F))))=_
    rw[Polynomial.map_monomial,map_one]
   rw[hmonk]
   simp only[←map_pow Polynomial.C,map_mul Polynomial.C]
   ring
  rw[hFmodel_eq]
  dsimp only[FQ]
  rw[←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun e _=> ?_
  rw[←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _=> ?_
  rw[←sub_mul, ←map_sub,hQ_coeff e k]
  have hdvd1:=map_dvd liftJR (hmod_entry (polyEntry e k) (hdeg e k))
  have hXmap:liftJR (Polynomial.X^(g+1))=Polynomial.X^(g+1):=by
   simp[liftJR]
  rw[hXmap] at hdvd1
  exact dvd_mul_of_dvd_left hdvd1 _
 have hY0_sub:Polynomial.C Y0-liftJR cEps =
   Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0)+liftJR Δ:=by
  have hC0:liftJR (Polynomial.C c0)=Polynomial.C (MvPolynomial.C (Polynomial.C c0)):=by
   change Polynomial.map sfToJR (Polynomial.C c0)=_
   rw[Polynomial.map_C];rfl
  have hΔ:liftJR Δ=Polynomial.C (MvPolynomial.C (Polynomial.C c0))-liftJR cEps:=by
   dsimp only[Δ];rw[map_sub,hC0]
  rw[hΔ];dsimp only[Y0];rw[map_add];ring
 have hFmodel_coeff (r:ℕ) (hr:r≤g):
   (MvPolynomial.C (Polynomial.X^(L-2*r)):JR)∣F_model.coeff r:=by
  have hdvd_mul (d0:JR) (A P:Polynomial JR) (hP:∀t≤r,d0∣P.coeff t):
    ∀t≤r,d0∣(A*P).coeff t:=by
   intro t ht
   rw[Polynomial.coeff_mul]
   refine Finset.dvd_sum fun x hx=> ?_
   rw[Finset.mem_antidiagonal] at hx
   exact dvd_mul_of_dvd_right (hP x.2 (by omega)) _
  dsimp only[F_model]
  refine hdvd_mul _ _ _ (fun t ht=> ?_) r le_rfl
  rw[Polynomial.finsetSum_coeff]
  refine Finset.dvd_sum fun m _=> ?_
  refine hdvd_mul _ _ _ (fun s hs=> ?_) t ht
  let algJR:Algebra F (Polynomial JR):=(Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
  letI:Algebra F (Polynomial JR):=algJR
  have hbaseF2:∀x:F,baseJR (Polynomial.C x)=algebraMap F (Polynomial JR) x:=fun x=>by
   change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C x))) =
    Polynomial.C (MvPolynomial.C (Polynomial.C (inc x)))
   rw[Polynomial.map_C]
  rw[hY0_sub,eval₂_add_hasseY baseJR hbaseF2
   (Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0)) (liftJR Δ)
   (Polynomial.C Y1) (Polynomial.C Y2) D (V m) (hVD m)]
  rw[Polynomial.finsetSum_coeff]
  refine Finset.dvd_sum fun j _=> ?_
  by_cases hj:j≤r
  · have hevalC:
      MvPolynomial.eval₂Hom baseJR
       ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2]
       (kdM j (V m)) =
      Polynomial.C (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
       ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,Y1,Y2] (kdM j (V m))):=by
     have hcomp:MvPolynomial.eval₂Hom baseJR
       ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2] =
       Polynomial.C.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
        ![MvPolynomial.C Polynomial.X*MvPolynomial.X 0,Y1,Y2]):=by
      apply MvPolynomial.ringHom_ext
      · intro p
        rw[MvPolynomial.eval₂Hom_C]
        change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p))
        rw[MvPolynomial.eval₂Hom_C]
      · intro k
        fin_cases k
        · rw[MvPolynomial.eval₂Hom_X']
          change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0))
          rw[MvPolynomial.eval₂Hom_X'];rfl
        · rw[MvPolynomial.eval₂Hom_X']
          change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1))
          rw[MvPolynomial.eval₂Hom_X'];rfl
        · rw[MvPolynomial.eval₂Hom_X']
          change Polynomial.C _=Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2))
          rw[MvPolynomial.eval₂Hom_X'];rfl
     exact RingHom.congr_fun hcomp (kdM j (V m))
    have hY1:Y1=MvPolynomial.X 0+MvPolynomial.C Polynomial.X*MvPolynomial.X 1:=add_comm _ _
    have hY2:Y2=MvPolynomial.X 1+MvPolynomial.C Polynomial.X*MvPolynomial.X 2:=add_comm _ _
    rw[hevalC,hY1,hY2,Polynomial.coeff_mul_C]
    refine dvd_mul_of_dvd_right (dvd_trans ?_ (kdu inc (L-2*j) (kdM j (V m)) (hVker m j (hj.trans hr)))) _
    exact map_dvd MvPolynomial.C (pow_dvd_pow Polynomial.X (by omega))
  ·
   have hdvd_X:Polynomial.X^(r+1)∣(liftJR Δ)^j:=by
    have h1:Polynomial.X∣liftJR Δ:=by
     have:=map_dvd liftJR hX_dvd_Δ
     simpa[liftJR] using this
    exact dvd_trans (pow_dvd_pow Polynomial.X (by omega:r+1≤j)) (pow_dvd_pow_of_dvd h1 j)
   obtain⟨U,hU⟩:=dvd_mul_of_dvd_left hdvd_X
    (MvPolynomial.eval₂Hom baseJR
     ![Polynomial.C (MvPolynomial.C Polynomial.X*MvPolynomial.X 0),Polynomial.C Y1,Polynomial.C Y2]
     (kdM j (V m)))
   rw[hU,Polynomial.coeff_X_pow_mul',if_neg (by omega)]
   exact dvd_zero _
 intro r hr
 rw[←hFQ_coeff r]
 have hdiff0:(FQ-F_model).coeff r=0:=by
  obtain⟨U,hU⟩:=hFQ_mod
  rw[hU,Polynomial.coeff_X_pow_mul',if_neg (by omega)]
 have heq:FQ.coeff r=F_model.coeff r:=sub_eq_zero.mp (by rwa[←Polynomial.coeff_sub])
 rw[heq]
 exact hFmodel_coeff r hr
end SimplePoleKerSec
end
end dRo.dRq
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
section
section
namespace dRo.dRq
noncomputable section
open Polynomial MvPolynomial Finset
open dRo.dRr (ftm fup ftk ft4 ft6 ftP)
open dZX.dZY (kbT ftH hasse2 kdH kdI kdJ kdL)
open dZW (ke9)
open kbE (Seed kbN Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable{F:Type} [Field F]
set_option maxSynthPendingDepth 16 in
def kci(w t u L _g q k:ℕ):=min (khe w t u L 0 q k) (kgO w t u L q k)
theorem kdd(w t u L g q k:ℕ):
  let kcB:=((Finset.range (min q t+1)) ×ˢ (Finset.range (u+1))).filter
   (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k+ji.1+ji.2∧k+ji.1+ji.2<w+L)
  ∃v:Fin (kci w t u L g q k)→(kcB→F),
   LinearIndependent F v ∧
   ∀idx:Fin (kci w t u L g q k), ∀r≤g,
    ft6 F (L-2*r) (ft4 F (kdM r
     (∑ji:kcB,v idx ji •
      MvPolynomial.monomial (kdT (q-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
       (Polynomial.monomial (k+ji.1.1+ji.1.2-w) (1:F)))))=0:=by
 obtain⟨v,hv,hk⟩:=kdf (F:=F) w t u L g q k
 have hl:kci w t u L g q k≤kgO w t u L q k:=min_le_right ..
 exact⟨v ∘ Fin.castLE hl,hv.comp _ (Fin.castLE_injective hl),fun j=>hk _⟩
def kgS(D w:ℕ)(t₀:ℕ)(u L g k:ℕ):ℕ:=
 ∑q∈Finset.range (D+1),kci w t₀ u L g q k
def kgR(D w:ℕ)(t₀:ℕ)(u L g k:ℕ):ℕ:=
 ∑q∈Finset.range (D+1),q*kci w t₀ u L g q k
def kgQ(D w:ℕ)(t₀:ℕ)(u L g k:ℕ):ℕ:=
 kgR D w t₀ u L g k-kdE (fun q=>kca w t₀ u L q k) D (kgS D w t₀ u L g k)
def kg0(D w:ℕ)(t₀:ℕ)(u L g:ℕ):ℕ:=
 ∑k∈Finset.range (w+L),kgS D w t₀ u L g k
def kgP(D w:ℕ)(t₀:ℕ)(u L g:ℕ):ℕ:=
 ∑k∈Finset.range (w+L),kgQ D w t₀ u L g k
def kbS(F:Type)[Field F](i:Fin 2)(B L D w:ℕ)(t₀:ℕ)(u g:ℕ)(a b c':F):
  Submodule F (kbP F i B L D w t₀ u) where
 carrier:={P | ∀r≤g,
  (MvPolynomial.C (Polynomial.X^(L-2*r)):ftH (kbN F)) ∣
   fuv Polynomial.X (Polynomial.C (residue i a b c')) (kgd i r P.1)}
 zero_mem':=fun r _=>by simp
 add_mem':=fun {P Q} hP hQ r hr=>by
  change _∣fuv _ _ (kgd i r (P.1+Q.1))
  rw[map_add,map_add]
  exact dvd_add (hP r hr) (hQ r hr)
 smul_mem':=fun s {P} hP r hr=>by
  change _∣fuv _ _ (kgd i r (s•P.1))
  rw[map_smul,map_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right (hP r hr) _
set_option maxSynthPendingDepth 16 in
private lemma kef{F:Type} [Field F]{i:Fin 2}
  {B L D w:ℕ}{t₀:ℕ}{u g:ℕ}{a b c':F}{ι:Type*} [Fintype ι]
  (v:ι→kbS F i B L D w t₀ u g a b c'):
  LinearIndependent F v↔ ∀f:ι→F, ∑x:ι,f x•v x=0→ ∀x,f x=0:=
 Fintype.linearIndependent_iff
private theorem kg4(F:Type)[Field F](i:Fin 2)
  (B L D w:ℕ)(t₀:ℕ)(u g:ℕ)(a b c':F)(hb:b≠0)(k:Fin (w+L)):
  ∃(m:ℕ) (vecs:Fin m→kbS F i B L D w t₀ u g a b c'),
   (B+1)*kgS D w t₀ u L g k.1-kgQ D w t₀ u L g k.1≤ m ∧
   LinearIndependent F vecs ∧
   ∀idx e aX s,kgb (vecs idx).1.1 e aX s≠0 →
    aX+w=k.1+(e 1+2*e 2):=by
 classical
 let colsOf (q:ℕ):=
  ((Finset.range (min q t₀+1)) ×ˢ (Finset.range (u+1))).filter
   (fun ji=>ji.2≤ji.1∧ji.1+ji.2≤w∧w≤k.1+ji.1+ji.2∧k.1+ji.1+ji.2<w+L)
 have hblk (q:Fin (D+1)):=kdd (F:=F) w t₀ u L g q.1 k.1
 choose vblk hvblk_li hvblk_ker using hblk
 let SigIdx:=Σ q:Fin (D+1),Fin (kci w t₀ u L g q.1 k.1)
 let s:=kgS D w t₀ u L g k.1
 have hcardSig:Fintype.card SigIdx=s:=by
  simp only[SigIdx,s,kgS,Fintype.card_sigma,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun q=>kci w t₀ u L g q k.1) (D+1)
 let eqvSig:Fin s ≃ SigIdx:=(Fintype.equivFinOfCardEq hcardSig).symm
 let V (idx:Fin s):ftk F:=
  let q:=(eqvSig idx).1
  let jx:=(eqvSig idx).2
  ∑ji:colsOf q.1,vblk q jx ji •
   MvPolynomial.monomial (kdT (q.1-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
    (Polynomial.monomial (k.1+ji.1.1+ji.1.2-w) (1:F))
 let degV (idx:Fin s):ℕ:=(eqvSig idx).1.1
 have hV_supp (idx:Fin s) (e:Fin 3 →₀ ℕ) (aX:ℕ) (hnz:((V idx).coeff e).coeff aX≠0):
   ftm D w t₀ u e∧e 0+e 1+e 2=degV idx∧aX<L∧aX+w=k.1+(e 1+2*e 2):=by
  set q:=(eqvSig idx).1
  set jx:=(eqvSig idx).2
  change ((∑ji:colsOf q.1,vblk q jx ji •
   (MvPolynomial.monomial (kdT (q.1-ji.1.1) (ji.1.1-ji.1.2) ji.1.2)
    (Polynomial.monomial (k.1+ji.1.1+ji.1.2-w) (1:F)):ftk F)).coeff e).coeff aX≠0 at hnz
  rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff] at hnz
  obtain⟨ji,_,hji_nz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hji:=ji.2
  simp only[colsOf,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
  rw[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial] at hji_nz
  split_ifs at hji_nz with heq
  · subst heq
    rw[Polynomial.coeff_smul,Polynomial.coeff_monomial,Finsupp.single_apply] at hji_nz
    split_ifs at hji_nz with haeq
    · subst haeq
      have hqeq:q.1-ji.1.1+(ji.1.1-ji.1.2)+ji.1.2=q.1:=by omega
      refine⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp only[kdW,kdU,kdV];omega
      · simp only[kdW,kdU,kdV];omega
      · simp only[kdV];omega
      · simp only[kdU,kdV];omega
      · simp only[kdW,kdU,kdV,degV];omega
      · omega
      · simp only[kdU,kdV];omega
    · simp at hji_nz
  · simp at hji_nz
 have hV_li:LinearIndependent F V:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc idx
  set q:=(eqvSig idx).1
  have hq_sum: ∑jx:Fin (kci w t₀ u L g q.1 k.1),c (eqvSig.symm ⟨q,jx⟩)•vblk q jx=0:=by
   ext ji
   simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
   have hji:=ji.2
   simp only[Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji
   let e0:=kdT (q.1-ji.1.1) (ji.1.1-ji.1.2) ji.1.2
   let a0:=k.1+ji.1.1+ji.1.2-w
   have hval:=congrArg (fun H:ftk F=>(H.coeff e0).coeff a0) hc
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,
    show((0:ftk F).coeff e0).coeff a0=0 from by simp] at hval
   rw[←hval]
   rw[←Equiv.sum_comp eqvSig.symm,Fintype.sum_sigma]
   rw[Finset.sum_eq_single q]
   · apply Finset.sum_congr rfl;intro jx _
     rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
     congr 1
     dsimp only[V]
     rw[Equiv.apply_symm_apply,MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
     rw[Finset.sum_eq_single ji]
     · simp[e0,a0]
     · intro ji' _ hjine
       have hene:kdT (q.1-ji'.1.1) (ji'.1.1-ji'.1.2) ji'.1.2≠e0:=by
        intro h;apply hjine;apply Subtype.ext
        have h1:=congrArg (fun g:Fin 3 →₀ ℕ=>g 1) h
        have h2:=congrArg (fun g:Fin 3 →₀ ℕ=>g 2) h
        simp only[e0,kdU,kdV] at h1 h2
        have hji':=ji'.2
        simp only[colsOf,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hji'
        exact Prod.ext (by omega) h2
       simp[MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,hene]
     · intro h';exact(h' (Finset.mem_univ _)).elim
   · intro q' _ hqne
     apply Finset.sum_eq_zero;intro jx _
     rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
     have h0:((V (eqvSig.symm ⟨q',jx⟩)).coeff e0).coeff a0=0:=by
      by_contra hnz
      have hs:=hV_supp (eqvSig.symm ⟨q',jx⟩) e0 a0 hnz
      have hdeg_e0:e0 0+e0 1+e0 2=q.1:=by
       simp only[e0,kdW,kdU,kdV];omega
      have:q'.1=q.1:=by simpa[degV,hdeg_e0] using hs.2.1.symm
      exact hqne (Fin.ext this)
     rw[h0,mul_zero]
   · intro h';exact(h' (Finset.mem_univ _)).elim
  have h0:=Fintype.linearIndependent_iff.mp (hvblk_li q) _ hq_sum (eqvSig idx).2
  rw[show(⟨q,(eqvSig idx).2⟩:SigIdx)=eqvSig idx from Sigma.eta _,Equiv.symm_apply_apply] at h0
  exact h0
 by_cases ha0:a=0
 ·
  let m:=(B+1)*s
  let eqvM:Fin m ≃ Fin (B+1)×Fin s:=(finProdFinEquiv).symm
  let toSrc (p:Fin (B+1)) (idx:Fin s):kbT F:=
   MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F))) (V idx) *
    MvPolynomial.C (Polynomial.C (MvPolynomial.X i^p.1))
  have hcoeff_toSrc (p:Fin (B+1)) (idx:Fin s) (e:Fin 3 →₀ ℕ) (aX:ℕ) (sv:Fin 2 →₀ ℕ):
    kgb (toSrc p idx) e aX sv =
     if sv=Finsupp.single i p.1 then ((V idx).coeff e).coeff aX else 0:=by
   simp only[kgb,toSrc,mul_comm _ (MvPolynomial.C _),MvPolynomial.coeff_C_mul,
    Polynomial.coeff_C_mul,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
    MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul',
    MvPolynomial.coeff_smul,MvPolynomial.coeff_monomial,smul_eq_mul]
   by_cases h:Finsupp.single i p.1=sv
   · rw[if_pos h,if_pos h.symm,mul_one]
   · rw[if_neg h,if_neg (Ne.symm h),mul_zero]
  let vecs:Fin m→kbS F i B L D w t₀ u g a b c':=fun t_idx=>
   let p:=(eqvM t_idx).1
   let idx:=(eqvM t_idx).2
   ⟨⟨toSrc p idx,fun e aX sv hnz=>by
     rw[hcoeff_toSrc] at hnz
     split_ifs at hnz with hsv
     · subst hsv
       have hs:=hV_supp idx e aX hnz
       refine⟨hs.1,hs.2.2.1,by simp;omega, ?_⟩
       fin_cases i<;>simp[ke9]
     · exact(hnz rfl).elim⟩,
    fun r hr=>by
     have hhasse:kgd i r (toSrc p idx) =
       if r≤p.1 then
        (p.1.choose r:F)•(MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R:=F))) (V idx) *
         MvPolynomial.C (Polynomial.C (MvPolynomial.X i^(p.1-r))))
       else 0:=by
      apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro aX;apply MvPolynomial.ext;intro sv
      change (((kgd i r (toSrc p idx)).coeff e).coeff aX).coeff sv=_
      rw[kcu]
      have hsc:(((toSrc p idx).coeff e).coeff aX) =
        (((V idx).coeff e).coeff aX)•(MvPolynomial.X i^p.1:Seed F):=by
       apply MvPolynomial.ext;intro sv'
       change kgb (toSrc p idx) e aX sv'=_
       rw[hcoeff_toSrc,MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_smul,
        MvPolynomial.coeff_monomial,smul_eq_mul]
       by_cases h:sv'=Finsupp.single i p.1
       · rw[if_pos h,if_pos h.symm,mul_one]
       · rw[if_neg h,if_neg (Ne.symm h),mul_zero]
      rw[hsc,map_smul,MvPolynomial.coeff_smul]
      have hseed_pow:kbD.kfS (R:=F) i r (MvPolynomial.X i^p.1) =
        if r≤p.1 then (p.1.choose r:F)•(MvPolynomial.X i^(p.1-r):Seed F) else 0:=by
       change (kbD.translation i (MvPolynomial.X i^p.1)).coeff r=_
       have htr:kbD.translation i (MvPolynomial.X i^p.1:Seed F) =
         (Polynomial.C (MvPolynomial.X i)+Polynomial.X)^p.1:=by
        simp[kbD.translation]
       rw[htr,add_comm,add_pow,Polynomial.finsetSum_coeff]
       by_cases hrp:r≤p.1
       · rw[if_pos hrp,Finset.sum_eq_single r]
         · rw[←map_pow Polynomial.C,
            show(p.1.choose r:Polynomial (Seed F))=Polynomial.C (p.1.choose r:Seed F) from by simp,
            mul_assoc, ←map_mul,mul_comm (Polynomial.X^r),Polynomial.coeff_C_mul_X_pow,
            if_pos rfl,MvPolynomial.smul_eq_C_mul,mul_comm]
           simp
         · intro j _ hjne
           rw[←map_pow Polynomial.C,
            show(p.1.choose j:Polynomial (Seed F))=Polynomial.C (p.1.choose j:Seed F) from by simp,
            mul_assoc, ←map_mul,mul_comm (Polynomial.X^j),Polynomial.coeff_C_mul_X_pow,
            if_neg (Ne.symm hjne)]
         · intro h';exact(h' (Finset.mem_range.mpr (by omega))).elim
       · rw[if_neg hrp]
         apply Finset.sum_eq_zero;intro j hj
         rw[Finset.mem_range] at hj
         rw[←map_pow Polynomial.C,
          show(p.1.choose j:Polynomial (Seed F))=Polynomial.C (p.1.choose j:Seed F) from by simp,
          mul_assoc, ←map_mul,mul_comm (Polynomial.X^j),Polynomial.coeff_C_mul_X_pow,
          if_neg (by omega)]
      rw[hseed_pow]
      split_ifs with hrp
      · rw[MvPolynomial.coeff_smul,MvPolynomial.coeff_smul,Polynomial.coeff_smul,
         MvPolynomial.coeff_smul,mul_comm _ (MvPolynomial.C _),MvPolynomial.coeff_C_mul,
         Polynomial.coeff_C_mul,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,
         Polynomial.coeff_map,mul_comm (MvPolynomial.X i^(p.1-r)) (MvPolynomial.C _),
         MvPolynomial.C_mul',MvPolynomial.coeff_smul,smul_eq_mul,
         smul_eq_mul,smul_eq_mul,smul_eq_mul]
        ring
      · simp
     rw[hhasse]
     split_ifs with hrp
     · rw[map_smul,map_mul,Algebra.smul_def]
       refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
       have hres0:residue i a b c'=0:=by simp[ha0,residue]
       rw[hres0,map_zero,kdm]
       have h0ker:=hvblk_ker (eqvSig idx).1 (eqvSig idx).2 0 (Nat.zero_le g)
       have hhasse0:kdM 0 (V idx)=V idx:=by
        conv_lhs=>rw[(V idx).as_sum,map_sum]
        conv_rhs=>rw[(V idx).as_sum]
        apply Finset.sum_congr rfl;intro e _
        rw[kdN];simp[Finsupp.single_zero]
       rw[hhasse0] at h0ker
       refine dvd_trans ?_ (kdu (algebraMap F (kbN F)) L (V idx) h0ker)
       exact map_dvd MvPolynomial.C (pow_dvd_pow Polynomial.X (Nat.sub_le L _))
     · simp⟩
  refine⟨m,vecs,by dsimp only[m,s];omega, ?_, ?_⟩
  · rw[kef]
    intro cf hc' t_idx
    set p:=(eqvM t_idx).1
    have hV0: ∑idx:Fin s,cf (eqvM.symm (p,idx))•V idx=0:=by
     apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro aX
     rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,
      show((0:ftk F).coeff e).coeff aX=0 from by simp]
     have hval:=congrArg (fun P:kbS F i B L D w t₀ u g a b c'=>
      kgb P.1.1 e aX (Finsupp.single i p.1)) hc'
     simp only[Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,kgb,
      MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,
      Polynomial.coeff_smul,smul_eq_mul] at hval
     rw[show(((0:kbT F).coeff e).coeff aX).coeff (Finsupp.single i p.1)=0 from by simp] at hval
     rw[←hval, ←Equiv.sum_comp eqvM.symm,Fintype.sum_prod_type]
     rw[Finset.sum_eq_single p]
     · apply Finset.sum_congr rfl;intro idx _
       rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
       congr 1
       change ((V idx).coeff e).coeff aX =
        kgb (toSrc (eqvM (eqvM.symm (p,idx))).1 (eqvM (eqvM.symm (p,idx))).2) e aX (Finsupp.single i p.1)
       rw[Equiv.apply_symm_apply,hcoeff_toSrc,if_pos rfl]
     · intro p' _ hpne
       apply Finset.sum_eq_zero;intro idx _
       change cf (eqvM.symm (p',idx)) *
        kgb (toSrc (eqvM (eqvM.symm (p',idx))).1 (eqvM (eqvM.symm (p',idx))).2) e aX (Finsupp.single i p.1)=0
       rw[Equiv.apply_symm_apply,hcoeff_toSrc]
       have hne:Finsupp.single i p.1≠Finsupp.single i p'.1:=fun h=>
        hpne (Fin.ext (by simpa using (congrArg (fun f:Fin 2 →₀ ℕ=>f i) h).symm))
       rw[if_neg hne,mul_zero]
     · intro h';exact(h' (Finset.mem_univ _)).elim
    have h0:=Fintype.linearIndependent_iff.mp hV_li _ hV0 (eqvM t_idx).2
    rw[show(p,(eqvM t_idx).2)=eqvM t_idx from Prod.eta _,Equiv.symm_apply_apply] at h0
    exact h0
  · intro t_idx e aX sv hnz
    change kgb (toSrc (eqvM t_idx).1 (eqvM t_idx).2) e aX sv≠0 at hnz
    rw[hcoeff_toSrc] at hnz
    split_ifs at hnz with hsv
    · exact(hV_supp (eqvM t_idx).2 e aX hnz).2.2.2
    · exact(hnz rfl).elim
 ·
  let GradeRows:Finset ((Fin 3 →₀ ℕ)×ℕ):=
   ((khd D w t₀ u) ×ˢ (Finset.range L)).filter
    (fun ea=>ea.2+w=k.1+(ea.1 1+2*ea.1 2))
  let M:Fin s→GradeRows→ Polynomial F:=fun idx r=>
   kg9 (V idx) r.1.1 r.1.2
  have hnzM:∃σ:Fin s ↪ GradeRows,(Matrix.of fun idx j=>M idx (σ j)).det≠0:=by
   have hli0:LinearIndependent F (fun idx:Fin s=>fun r:GradeRows=>(M idx r).eval 0):=by
    rw[Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hV_li c
    apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro aX
    rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff,
     show((0:ftk F).coeff e).coeff aX=0 from by simp]
    by_cases hmem:(e,aX)∈GradeRows
    · have h0:=congrFun hc ⟨(e,aX),hmem⟩
      simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,M,
       khb] at h0
      simpa[MvPolynomial.coeff_smul,Polynomial.coeff_smul] using h0
    · apply Finset.sum_eq_zero;intro idx _
      rw[MvPolynomial.coeff_smul,Polynomial.coeff_smul,smul_eq_mul]
      have h0:((V idx).coeff e).coeff aX=0:=by
       by_contra hnz
       have hs:=hV_supp idx e aX hnz
       exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨kes.mpr hs.1,Finset.mem_range.mpr hs.2.2.1⟩,hs.2.2.2⟩)
      rw[h0,mul_zero]
   obtain⟨σ,hσ⟩:=kde _ hli0
   refine⟨σ,fun h0=>hσ ?_⟩
   have hmap:=RingHom.map_det (Polynomial.evalRingHom (0:F)) (Matrix.of fun idx j=>M idx (σ j))
   rw[h0,map_zero] at hmap
   simpa[Matrix.map] using hmap.symm
  have hM_deg (idx:Fin s) (r:GradeRows):
    (M idx r).natDegree≤degV idx-(r.1.1 0+r.1.1 1+r.1.1 2) ∧
    (degV idx<r.1.1 0+r.1.1 1+r.1.1 2→M idx r=0):=by
   unfold M kg9
   constructor
   · refine(Polynomial.natDegree_sum_le _ _).trans ?_
     rw[Finset.fold_max_le]
     refine⟨Nat.zero_le _,fun d hd=> ?_⟩
     dsimp only[Function.comp_apply]
     split_ifs with h
     · by_cases hnz:((V idx).coeff d).coeff r.1.2=0
       · simp[hnz]
       · have hs:=hV_supp idx d r.1.2 hnz
         have hsub:d 0-r.1.1 0=degV idx-(r.1.1 0+r.1.1 1+r.1.1 2):=by omega
         rw[hsub]
         exact(Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
     · simp
   · intro hlt
     apply Finset.sum_eq_zero;intro d hd
     split_ifs with h
     · by_cases hnz:((V idx).coeff d).coeff r.1.2=0
       · simp[hnz]
       · have hs:=hV_supp idx d r.1.2 hnz;omega
     · rfl
  have hdegM (σ:Fin s ↪ GradeRows):
    (Matrix.of fun idx j=>M idx (σ j)).det.natDegree≤kgQ D w t₀ u L g k.1:=by
   rw[Matrix.det_apply]
   refine(Polynomial.natDegree_sum_le _ _).trans ?_
   rw[Finset.fold_max_le]
   refine⟨Nat.zero_le _,fun π _=> ?_⟩
   dsimp only[Function.comp_apply]
   rw[Units.smul_def,zsmul_eq_mul,
    show((π.sign:ℤ):Polynomial F)=Polynomial.C ((π.sign:ℤ):F) from by simp]
   refine(Polynomial.natDegree_C_mul_le _ _).trans ?_
   by_cases hvalid:∀j:Fin s,(σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2≤degV (π j)
   · have hprod_le:(∏j:Fin s,M (π j) (σ j)).natDegree ≤
       ∑j:Fin s,(degV (π j)-((σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2)):=
      (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _=>(hM_deg (π j) (σ j)).1)
     have hsum_degV: ∑j:Fin s,degV (π j)=kgR D w t₀ u L g k.1:=by
      rw[Equiv.sum_comp π degV, ←Equiv.sum_comp eqvSig.symm]
      simp only[degV,Equiv.apply_symm_apply]
      rw[Fintype.sum_sigma]
      simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
      exact Fin.sum_univ_eq_sum_range (fun q=>q*kci w t₀ u L g q k.1) (D+1)
     have hsum_degR:kdE (fun q=>kca w t₀ u L q k.1) D s ≤
       ∑j:Fin s,((σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2):=by
      apply kdG D (fun r:GradeRows=>r.1.1 0+r.1.1 1+r.1.1 2)
      · intro r
        have hr:=(Finset.mem_product.mp (Finset.mem_filter.mp r.2).1).1
        exact(kes.mp hr).1
      · intro q hqD
        let proj:GradeRows→ℕ×ℕ:=fun r=>(r.1.1 1+r.1.1 2,r.1.1 2)
        have hcard_le:(Finset.univ.filter (fun r:GradeRows=>r.1.1 0+r.1.1 1+r.1.1 2=q)).card ≤
          (colsOf q).card:=by
         refine Finset.card_le_card_of_injOn proj ?_ ?_
         · intro r hr
           simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hr
           have hr2:=r.2
           simp only[GradeRows,Finset.mem_filter,Finset.mem_product,kes,
            ftm,Finset.mem_range] at hr2
           rw[hr] at hr2
           simp only[Finset.mem_coe,colsOf,Finset.mem_filter,Finset.mem_product,
            Finset.mem_range,proj]
           refine⟨⟨by omega,by omega⟩,by omega,by omega,by omega,by omega⟩
         · intro r1 hr1 r2 hr2 hproj
           simp only[Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hr1 hr2
           have h1:=(Finset.mem_filter.mp r1.2).2
           have h2:=(Finset.mem_filter.mp r2.2).2
           have hp1:=congrArg Prod.fst hproj
           have hp2:=congrArg Prod.snd hproj
           dsimp only[proj] at hp1 hp2
           apply Subtype.ext;apply Prod.ext
           · ext idx';fin_cases idx'
             · change r1.1.1 0=r2.1.1 0;omega
             · change r1.1.1 1=r2.1.1 1;omega
             · change r1.1.1 2=r2.1.1 2;omega
           · omega
        exact hcard_le
     have hsub_sum: ∑j:Fin s,(degV (π j)-((σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2)) +
       ∑j:Fin s,((σ j).1.1 0+(σ j).1.1 1+(σ j).1.1 2) =
       ∑j:Fin s,degV (π j):=by
      rw[←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _=>Nat.sub_add_cancel (hvalid j)
     unfold kgQ
     dsimp only[Matrix.of_apply,s] at hprod_le hsum_degV hsum_degR hsub_sum ⊢
     omega
   · push Not at hvalid
     obtain⟨j0,hj0⟩:=hvalid
     have h0: ∏j:Fin s,M (π j) (σ j)=0:=
      Finset.prod_eq_zero (Finset.mem_univ j0) ((hM_deg (π j0) (σ j0)).2 hj0)
     simp[h0]
  obtain⟨N,hNspan,hNli,hNdeg⟩:=kfo M hnzM hdegM
  choose cN hcN using hNspan
  let ShiftIdx:=Σ idx:Fin s,Fin (B+1-kcw (N idx))
  let m:=Fintype.card ShiftIdx
  let eqvM:Fin m ≃ ShiftIdx:=(Fintype.equivFinOfCardEq rfl).symm
  have hm_ge:(B+1)*s-kgQ D w t₀ u L g k.1≤ m:=by
   have h1:=keU B (fun idx:Fin s=>kcw (N idx))
   rw[mul_comm s (B+1)] at h1
   have hcard:m= ∑idx:Fin s,(B+1-kcw (N idx)):=by
    simp[m,ShiftIdx,Fintype.card_sigma]
   omega
  let polyEntryOf (x:ShiftIdx) (e:Fin 3 →₀ ℕ) (aX:ℕ):Polynomial F:=
   if h:(e,aX)∈GradeRows then Polynomial.X^(x.2:ℕ)*N x.1 ⟨(e,aX),h⟩ else 0
  have hpoly_deg (x:ShiftIdx) (e:Fin 3 →₀ ℕ) (aX:ℕ):(polyEntryOf x e aX).natDegree≤B:=by
   dsimp only[polyEntryOf]
   split_ifs with h
   · have h1:=Polynomial.natDegree_mul_le (p:=Polynomial.X^(x.2:ℕ)) (q:=N x.1 ⟨(e,aX),h⟩)
     have h2:=Polynomial.natDegree_X_pow_le (R:=F) (x.2:ℕ)
     have h3:=keT (N x.1) ⟨(e,aX),h⟩
     have h4:(x.2:ℕ)<B+1-kcw (N x.1):=x.2.2
     omega
   · simp
  let toSrc (x:ShiftIdx):kbT F:=
   ∑r∈GradeRows,
    MvPolynomial.monomial r.1 (Polynomial.monomial r.2
     (kcZ i (keF B a b c' (polyEntryOf x r.1 r.2))))
  have htoSrc_coeff (x:ShiftIdx) (e:Fin 3 →₀ ℕ) (aX:ℕ):
    ((toSrc x).coeff e).coeff aX=kcZ i (keF B a b c' (polyEntryOf x e aX)):=by
   dsimp only[toSrc]
   rw[MvPolynomial.coeff_sum,Polynomial.finsetSum_coeff]
   by_cases h:(e,aX)∈GradeRows
   · rw[Finset.sum_eq_single (e,aX)]
     · simp
     · intro r _ hrne
       by_cases h1:r.1=e
       · have h2:r.2≠aX:=fun h2=>hrne (Prod.ext h1 h2)
         simp[MvPolynomial.coeff_monomial,h1,Polynomial.coeff_monomial,h2]
       · simp[MvPolynomial.coeff_monomial,h1]
     · intro h';exact(h' h).elim
   · rw[Finset.sum_eq_zero]
     · simp[polyEntryOf,h,keF,kcZ]
     · intro r hr
       have hrne:r≠(e,aX):=fun heq=>h (heq ▸ hr)
       by_cases h1:r.1=e
       · have h2:r.2≠aX:=fun h2=>hrne (Prod.ext h1 h2)
         simp[MvPolynomial.coeff_monomial,h1,Polynomial.coeff_monomial,h2]
       · simp[MvPolynomial.coeff_monomial,h1]
  have htoSrc_slice (x:ShiftIdx):toSrc x∈kbP F i B L D w t₀ u:=by
   intro e aX sv hnz
   change (((toSrc x).coeff e).coeff aX).coeff sv≠0 at hnz
   rw[htoSrc_coeff,kc0] at hnz
   split_ifs at hnz with ho
   · have hmem:(e,aX)∈GradeRows:=by
      by_contra hnot
      simp[polyEntryOf,hnot,keF] at hnz
     have hdeg_mob:=keI B a b c' (polyEntryOf x e aX)
     have hsv:sv i≤B:=by
      by_contra hgt;push Not at hgt
      exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_mob hgt))
     have hgr:=Finset.mem_filter.mp hmem
     have hp:=Finset.mem_product.mp hgr.1
     exact⟨kes.mp hp.1,Finset.mem_range.mp hp.2,hsv,ho⟩
   · exact(hnz rfl).elim
  have htoSrc_ker (x:ShiftIdx):
    (⟨toSrc x,htoSrc_slice x⟩:kbP F i B L D w t₀ u)∈kbS F i B L D w t₀ u g a b c':=by
   apply kg1 i B L D g a b c' hb V
    (fun idx e he=>by
     obtain⟨aX,haX⟩:∃aX,((V idx).coeff e).coeff aX≠0:=by
      by_contra! hall;apply MvPolynomial.mem_support_iff.mp he
      apply Polynomial.ext;intro aX;simpa using hall aX
     have hs:=hV_supp idx e aX haX
     have hD:=(eqvSig idx).1.2;dsimp only[degV] at hs;omega)
    (fun idx r hr=>hvblk_ker (eqvSig idx).1 (eqvSig idx).2 r hr)
    (fun idx=>Polynomial.X^(x.2:ℕ)*cN x.1 idx)
    (polyEntryOf x)
    (hpoly_deg x)
    (toSrc x)
    (htoSrc_coeff x)
   intro R _ _ u0 y z v base hbase
   have hsum_GR:
     ∑e∈(toSrc x).support, ∑aX∈((toSrc x).coeff e).support,
      Polynomial.aeval u0 (polyEntryOf x e aX)*base (Polynomial.monomial aX 1)*y^e 0*z^e 1*v^e 2 =
     ∑r∈GradeRows,
      Polynomial.aeval u0 (polyEntryOf x r.1 r.2)*base (Polynomial.monomial r.2 1)*y^r.1 0*z^r.1 1*v^r.1 2:=by
    let S_sup:=(toSrc x).support.biUnion fun e=>((toSrc x).coeff e).support.image fun aX=>(e,aX)
    have hsub:S_sup⊆GradeRows:=by
     intro r hr
     simp only[S_sup,Finset.mem_biUnion,Finset.mem_image] at hr
     obtain⟨e,_,aX,haX,rfl⟩:=hr
     by_contra hnot
     apply Polynomial.mem_support_iff.mp haX
     rw[htoSrc_coeff];simp[polyEntryOf,hnot,keF,kcZ]
    have hL: ∑e∈(toSrc x).support, ∑aX∈((toSrc x).coeff e).support,
      Polynomial.aeval u0 (polyEntryOf x e aX)*base (Polynomial.monomial aX 1)*y^e 0*z^e 1*v^e 2 =
      ∑r∈S_sup,
       Polynomial.aeval u0 (polyEntryOf x r.1 r.2)*base (Polynomial.monomial r.2 1)*y^r.1 0*z^r.1 1*v^r.1 2:=by
     unfold S_sup
     rw[Finset.sum_biUnion]
     · apply Finset.sum_congr rfl;intro e _
       rw[Finset.sum_image]
       intro a1 _ a2 _ h;exact congrArg Prod.snd h
     · intro e1 _ e2 _ hne
       change Disjoint _ _;rw[Finset.disjoint_left]
       intro r h1 h2;simp only[Finset.mem_image] at h1 h2
       obtain⟨_,_,rfl⟩:=h1;obtain⟨_,_,heq⟩:=h2
       exact hne (congrArg Prod.fst heq).symm
    rw[hL]
    refine Finset.sum_subset hsub fun r hr hnot=> ?_
    have h0:((toSrc x).coeff r.1).coeff r.2=0:=by
     by_contra hnz
     apply hnot
     simp only[S_sup,Finset.mem_biUnion,Finset.mem_image]
     exact⟨r.1,MvPolynomial.mem_support_iff.mpr fun h=>hnz (by simp[h]),
      r.2,Polynomial.mem_support_iff.mpr hnz,rfl⟩
    rw[htoSrc_coeff] at h0
    have hp0:polyEntryOf x r.1 r.2=0:=by
     have hmob0:keF B a b c' (polyEntryOf x r.1 r.2)=keF B a b c' 0:=by
      apply kc1 i
      rw[h0];simp[keF,kcZ]
     exact keH B ha0 hb c' (hpoly_deg x r.1 r.2) (by simp) hmob0
    rw[hp0,map_zero,zero_mul,zero_mul,zero_mul,zero_mul]
   rw[hsum_GR]
   have hterm (r:(Fin 3 →₀ ℕ)×ℕ) (hr:r∈GradeRows):
     Polynomial.aeval u0 (polyEntryOf x r.1 r.2)*base (Polynomial.monomial r.2 1)*y^r.1 0*z^r.1 1*v^r.1 2 =
     ∑idx:Fin s,
      Polynomial.aeval u0 (Polynomial.X^(x.2:ℕ)*cN x.1 idx) *
       (Polynomial.aeval u0 (kg9 (V idx) r.1 r.2) *
        base (Polynomial.monomial r.2 1)*y^r.1 0*z^r.1 1*v^r.1 2):=by
    simp only[polyEntryOf,dif_pos hr,hcN x.1 ⟨r,hr⟩,Finset.mul_sum,map_sum,
     map_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro idx _;ring
   rw[Finset.sum_congr rfl hterm,Finset.sum_comm]
   apply Finset.sum_congr rfl;intro idx _
   rw[←Finset.mul_sum]
   congr 1
   apply kha (V idx) GradeRows _ u0 y z v base hbase
   intro d hd aX haX m hm
   have hs:=hV_supp idx d aX (Polynomial.mem_support_iff.mp haX)
   simp only[GradeRows,Finset.mem_filter,Finset.mem_product,kes,
    ftm,Finset.mem_range,kdW,kdU,kdV]
   have hdTri:=hs.1;unfold ftm at hdTri
   exact⟨⟨⟨by omega,by omega,hdTri.2.2.1,hdTri.2.2.2⟩,hs.2.2.1⟩,hs.2.2.2⟩
  let vecs:Fin m→kbS F i B L D w t₀ u g a b c':=fun t_idx=>
   ⟨⟨toSrc (eqvM t_idx),htoSrc_slice (eqvM t_idx)⟩,htoSrc_ker (eqvM t_idx)⟩
  refine⟨m,vecs,hm_ge, ?_, ?_⟩
  ·
   have hli_shift:=kfH (B:=B) N hNli
   rw[kef]
   intro cf hc' t_idx
   have hrel: ∑x:ShiftIdx,cf (eqvM.symm x)•(fun r:GradeRows=>Polynomial.X^(x.2:ℕ)*N x.1 r)=0:=by
    funext r
    simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
    have hdeg_sum:(∑x:ShiftIdx,cf (eqvM.symm x)•(Polynomial.X^(x.2:ℕ)*N x.1 r)).natDegree≤B:=by
     refine(Polynomial.natDegree_sum_le _ _).trans ?_
     rw[Finset.fold_max_le]
     refine⟨Nat.zero_le _,fun x _=> ?_⟩
     dsimp only[Function.comp_apply]
     have h1:=Polynomial.natDegree_smul_le (cf (eqvM.symm x)) (Polynomial.X^(x.2:ℕ)*N x.1 r)
     have h2:=hpoly_deg x r.1.1 r.1.2
     simp only[polyEntryOf,dif_pos r.2] at h2
     exact h1.trans h2
    apply keH B ha0 hb c' hdeg_sum (by simp)
    apply kc1 i
    have hval:=congrArg (fun P:kbS F i B L D w t₀ u g a b c'=>
     ((P.1.1.coeff r.1.1).coeff r.1.2)) hc'
    simp only[Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,MvPolynomial.coeff_sum,
     MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,Polynomial.coeff_smul] at hval
    rw[show((0:kbT F).coeff r.1.1).coeff r.1.2=0 from by simp] at hval
    have hmob_sum:keF B a b c' (∑x:ShiftIdx,cf (eqvM.symm x)•(Polynomial.X^(x.2:ℕ)*N x.1 r)) =
      ∑x:ShiftIdx,cf (eqvM.symm x)•keF B a b c' (polyEntryOf x r.1.1 r.1.2):=by
     have hadd:∀s0:Finset ShiftIdx,
       keF B a b c' (∑x∈s0,cf (eqvM.symm x)•(Polynomial.X^(x.2:ℕ)*N x.1 r)) =
        ∑x∈s0,cf (eqvM.symm x)•keF B a b c' (Polynomial.X^(x.2:ℕ)*N x.1 r):=by
      intro s0;induction s0 using Finset.induction_on with
      | empty=>simp[keF]
      | insert x s0 hx ih=>
       rw[Finset.sum_insert hx,keG,keJ,ih,Finset.sum_insert hx]
     rw[hadd]
     apply Finset.sum_congr rfl;intro x _;simp[polyEntryOf,dif_pos r.2]
    rw[hmob_sum,show keF B a b c' 0=0 from by simp[keF],
     show kcZ i (0:Polynomial F)=0 from by simp[kcZ],
     show kcZ i (∑x:ShiftIdx,cf (eqvM.symm x)•keF B a b c' (polyEntryOf x r.1.1 r.1.2)) =
      ∑x:ShiftIdx,cf (eqvM.symm x)•kcZ i (keF B a b c' (polyEntryOf x r.1.1 r.1.2)) from by
      simp only[kcZ,map_sum,map_smul]]
    rw[←hval, ←Equiv.sum_comp eqvM.symm]
    apply Finset.sum_congr rfl;intro x _
    congr 1
    change kcZ i (keF B a b c' (polyEntryOf x r.1.1 r.1.2)) =
     ((toSrc (eqvM (eqvM.symm x))).coeff r.1.1).coeff r.1.2
    rw[Equiv.apply_symm_apply,htoSrc_coeff]
   have h0:=Fintype.linearIndependent_iff.mp hli_shift _ hrel (eqvM t_idx)
   rw[Equiv.symm_apply_apply] at h0
   exact h0
  · intro t_idx e aX sv hnz
    change (((toSrc (eqvM t_idx)).coeff e).coeff aX).coeff sv≠0 at hnz
    rw[htoSrc_coeff] at hnz
    have hmem:(e,aX)∈GradeRows:=by
     by_contra hnot;simp[polyEntryOf,hnot,keF,kcZ] at hnz
    exact(Finset.mem_filter.mp hmem).2
set_option maxSynthPendingDepth 16 in
theorem kg5(F:Type)[Field F](i:Fin 2)
  (B L D w:ℕ)(t₀:ℕ)(u g:ℕ)(a b c':F)(hb:b≠0):
  (B+1)*kg0 D w t₀ u L g-kgP D w t₀ u L g ≤
   Module.finrank F (kbS F i B L D w t₀ u g a b c'):=by
 classical
 choose mG vecsG hmG hliG hsuppG using fun k:Fin (w+L)=>
  kg4 F i B L D w t₀ u g a b c' hb k
 let AllIdx:=Σ k:Fin (w+L),Fin (mG k)
 let allVecs:AllIdx→kbS F i B L D w t₀ u g a b c':=fun p=>vecsG p.1 p.2
 let toAmb:kbS F i B L D w t₀ u g a b c' →ₗ[F] kbT F:=
  (kbP F i B L D w t₀ u).subtype.comp (kbS F i B L D w t₀ u g a b c').subtype
 have hli_amb:LinearIndependent F (toAmb ∘ allVecs):=by
  rw[Fintype.linearIndependent_iff]
  intro c hc p
  have hk0: ∑j:Fin (mG p.1),c ⟨p.1,j⟩•toAmb (vecsG p.1 j)=0:=by
   apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro aX;apply MvPolynomial.ext;intro sv
   rw[show(((∑j:Fin (mG p.1),c ⟨p.1,j⟩•toAmb (vecsG p.1 j)).coeff e).coeff aX).coeff sv =
     ∑j:Fin (mG p.1),c ⟨p.1,j⟩*kgb (vecsG p.1 j).1.1 e aX sv from by
    simp only[toAmb,LinearMap.comp_apply,Submodule.coe_subtype,kgb,MvPolynomial.coeff_sum,
     MvPolynomial.coeff_smul,Polynomial.finsetSum_coeff,Polynomial.coeff_smul,smul_eq_mul]]
   rw[show(((0:kbT F).coeff e).coeff aX).coeff sv=0 from by simp]
   by_cases hgr:aX+w=p.1.1+(e 1+2*e 2)
   · have hval:=congrArg (fun P:kbT F=>kgb P e aX sv) hc
     rw[show kgb (∑q:AllIdx,c q•(toAmb ∘ allVecs) q) e aX sv =
       ∑q:AllIdx,c q*kgb (vecsG q.1 q.2).1.1 e aX sv from by
      simp only[kgb,Function.comp_apply,toAmb,LinearMap.comp_apply,
       Submodule.coe_subtype,allVecs,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,
       Polynomial.finsetSum_coeff,Polynomial.coeff_smul,smul_eq_mul]] at hval
     rw[show kgb (0:kbT F) e aX sv=0 from by simp[kgb]] at hval
     rw[Fintype.sum_sigma] at hval
     rw[Finset.sum_eq_single p.1] at hval
     · exact hval
     · intro k' _ hkne
       apply Finset.sum_eq_zero;intro j _
       have h0:kgb (vecsG k' j).1.1 e aX sv=0:=by
        by_contra hnz
        exact hkne (Fin.ext (by have:=hsuppG k' j e aX sv hnz;omega))
       rw[h0,mul_zero]
     · intro h';exact(h' (Finset.mem_univ _)).elim
   · apply Finset.sum_eq_zero;intro j _
     have h0:kgb (vecsG p.1 j).1.1 e aX sv=0:=by
      by_contra hnz;exact hgr (hsuppG p.1 j e aX sv hnz)
     rw[h0,mul_zero]
  have hker_toAmb:LinearMap.ker toAmb= ⊥ := by
   rw[LinearMap.ker_eq_bot]
   intro x y h;exact Subtype.ext (Subtype.ext h)
  have hliG_amb:LinearIndependent F (fun j=>toAmb (vecsG p.1 j)):=
   (hliG p.1).map' toAmb hker_toAmb
  exact Fintype.linearIndependent_iff.mp hliG_amb (fun j=>c ⟨p.1,j⟩) hk0 p.2
 have hli_all:LinearIndependent F allVecs:=hli_amb.of_comp toAmb
 haveI:Module.Finite F (kbP F i B L D w t₀ u):=
  kdj F i B L D w t₀ u
 haveI:IsNoetherian F (kbP F i B L D w t₀ u):=
  isNoetherian_of_isNoetherianRing_of_finite F _
 haveI:Module.Finite F (kbS F i B L D w t₀ u g a b c'):=
  Module.Finite.of_injective (kbS F i B L D w t₀ u g a b c').subtype Subtype.val_injective
 have hcard_le:Fintype.card AllIdx≤Module.finrank F (kbS F i B L D w t₀ u g a b c'):=
  hli_all.fintype_card_le_finrank
 have hsum_ge:(B+1)*kg0 D w t₀ u L g-kgP D w t₀ u L g≤Fintype.card AllIdx:=by
  rw[Fintype.card_sigma]
  simp only[Fintype.card_fin]
  have h1: ∑k:Fin (w+L),((B+1)*kgS D w t₀ u L g k.1-kgQ D w t₀ u L g k.1) ≤
    ∑k:Fin (w+L),mG k:=
   Finset.sum_le_sum fun k _=>hmG k
  have h2: ∑k:Fin (w+L),((B+1)*kgS D w t₀ u L g k.1) ≤
    (∑k:Fin (w+L),((B+1)*kgS D w t₀ u L g k.1-kgQ D w t₀ u L g k.1)) +
    ∑k:Fin (w+L),kgQ D w t₀ u L g k.1:=by
   rw[←Finset.sum_add_distrib]
   exact Finset.sum_le_sum fun k _=>by omega
  have hU: ∑k:Fin (w+L),((B+1)*kgS D w t₀ u L g k.1)=(B+1)*kg0 D w t₀ u L g:=by
   rw[←Finset.mul_sum,Fin.sum_univ_eq_sum_range];rfl
  have hG: ∑k:Fin (w+L),kgQ D w t₀ u L g k.1=kgP D w t₀ u L g:=by
   rw[Fin.sum_univ_eq_sum_range];rfl
  omega
 exact hsum_ge.trans hcard_le
end SimplePoleKerSec
end
end dRo.dRq
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
section
section
namespace dRo.dRq
noncomputable section
open Polynomial MvPolynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open kbE (Parameter kbC Seed kbN Exponent kgn genericPoint liftAt residue)
open kbF (kbA kb6 keQ keS keR fyV kcC kdv kcP kcD kdz kdx other_invol kgz kgo kfU kfV)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open scoped Polynomial BigOperators
set_option maxSynthPendingDepth 16 in
private lemma kee{F:Type} [Field F]
  {V W:Type*} [AddCommGroup V][Module F V][AddCommGroup W][Module F W]
  [Module.Finite F V][Module.Finite F W]
  (f:V →ₗ[F] W)(hinj:Function.Injective f)(hdim:Module.finrank F V=Module.finrank F W):
  Function.Bijective f:=
 ⟨hinj,LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hinj⟩
set_option maxSynthPendingDepth 16 in
private lemma kdk{F:Type} [Field F]{m n:ℕ}(A:Matrix (Fin m) (Fin n) F):
  A.rank+Module.finrank F (LinearMap.ker A.mulVecLin)=n:=by
 have h:=A.mulVecLin.finrank_range_add_finrank_ker
 rw[Module.finrank_fin_fun] at h
 exact h
set_option maxSynthPendingDepth 16 in
theorem kgZ
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : dZ0 h) (Crt : dZR D)
    (i : Fin 2) (B Lpole Dcap w : ℕ) (t₀ : ℕ) (u g K_low : ℕ)
    (hK : ∀ (a b c' : kbC), b ≠ 0 →
      K_low ≤ Module.finrank kbC (kbS kbC i B Lpole Dcap w t₀ u g a b c')) :
    Module.finrank L (kbP L i B (h * Lpole) Dcap w t₀ u) ≤
      h * ((B + 1) * Lpole * fup Dcap w t₀ u - K_low) +
      Module.finrank L
        (kbP L i B (h * Lpole) Dcap w t₀ u ⊓
          kgM Crt i Lpole g : Submodule L dZ1) := by
  classical
  have hoth_ne : ke9 i ≠ i := by fin_cases i <;> decide
  let BL : kbA D Crt i := kb6 hlo D Crt i
  let H_param : Polynomial Parameter := keQ D i
  let H_seed : Polynomial (Seed Parameter) := H_param.map MvPolynomial.C
  have hH_seed_monic (Lpole : ℕ) : (H_seed ^ Lpole).Monic :=
    (((keR hlo D i).monic).map MvPolynomial.C).pow Lpole
  let BasisIdx : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ) :=
    (khd Dcap w t₀ u) ×ˢ ((Finset.range (h * Lpole)) ×ˢ (Finset.range (B + 1)))
  let basisParam (col : BasisIdx) : kbT Parameter :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : Parameter)))
  let basisField (F : Type) [Field F] (col : BasisIdx) : kbT F :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : F)))
  have hmap_basis (F : Type) [Field F] (φ : Parameter →+* F) (col : BasisIdx) :
      kel φ (basisParam col) = basisField F col := by
    simp [kel, basisParam, basisField]
  let outParam (r : Fin (g + 1)) (col : BasisIdx) : kbT Parameter :=
    keK (H_seed ^ (Lpole - 2*r.1)) (kcm Dcap H_seed BL.num BL.den (kge i r.1 (basisParam col)))
  let RowIdx : Finset (Fin (g + 1) × (Fin 3 →₀ ℕ) × ℕ × Exponent) :=
    Finset.univ.biUnion fun r : Fin (g + 1) =>
      Finset.univ.biUnion fun col : BasisIdx =>
        (outParam r col).support.biUnion fun e =>
          ((outParam r col).coeff e).support.biUnion fun a =>
            (((outParam r col).coeff e).coeff a).support.image fun s => (r, e, a, s)
  let eCol : BasisIdx ≃ Fin BasisIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe BasisIdx)
  let eRow : RowIdx ≃ Fin RowIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe RowIdx)
  let M : Matrix (Fin RowIdx.card) (Fin BasisIdx.card) Parameter :=
    Matrix.of fun row col =>
      let r0 := (eRow.symm row).1
      kgb (outParam r0.1 (eCol.symm col)) r0.2.1 r0.2.2.1 r0.2.2.2
  have hker_iff (F : Type) [Field F] (φ : Parameter →+* F) (hden : MvPolynomial.map φ BL.den ≠ 0)
      (v : Fin BasisIdx.card → F) :
      (M.map φ).mulVecLin v = 0 ↔
        ∀ r ≤ g,
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ (Lpole - 2*r)) : ftH (kbN F)) ∣
            fuv (H_param.map φ) (liftAt φ BL.num BL.den)
              (kgd i r (∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col))) := by
    set P_F : kbT F := ∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col)
    set H_F : Polynomial (Seed F) := H_seed.map (MvPolynomial.map φ)
    have hH_F_monic (Lpole : ℕ) : (H_F ^ Lpole).Monic := by
      have hm := (hH_seed_monic Lpole).map (MvPolynomial.map φ)
      rwa [Polynomial.map_pow] at hm
    have hmulVec_iff : (M.map φ).mulVecLin v = 0 ↔
        ∀ r : Fin (g + 1),
          ∑ col : Fin BasisIdx.card, v col • kel φ (outParam r (eCol.symm col)) = 0 := by
      constructor
      · intro hv r
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
        change kgb (∑ col, v col • kel φ (outParam r (eCol.symm col))) e a s = 0
        simp only [kgb, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hmem : (r, e, a, s) ∈ RowIdx
        · have hrow := congrFun hv (eRow ⟨(r, e, a, s), hmem⟩)
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Pi.zero_apply, M, Matrix.of_apply, Equiv.symm_apply_apply] at hrow
          rw [← hrow]
          apply Finset.sum_congr rfl; intro col _
          change v col * kgb (kel φ (outParam r (eCol.symm col))) e a s =
            φ (kgb (outParam r (eCol.symm col)) e a s) * v col
          rw [kcr]; ring
        · apply Finset.sum_eq_zero; intro col _
          have h0 : kgb (outParam r (eCol.symm col)) e a s = 0 := by
            by_contra hnz
            apply hmem
            simp only [RowIdx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            refine ⟨r, eCol.symm col, e, MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [kgb, h]),
              a, Polynomial.mem_support_iff.mpr fun h => hnz (by simp [kgb, h]),
              s, MvPolynomial.mem_support_iff.mpr hnz, rfl⟩
          rw [show (((kel φ (outParam r (eCol.symm col))).coeff e).coeff a).coeff s =
              kgb (kel φ (outParam r (eCol.symm col))) e a s from rfl,
            kcr, h0, map_zero, mul_zero]
      · intro hsum
        funext row
        have hval := congrArg (fun X0 : kbT F =>
          kgb X0 (eRow.symm row).1.2.1 (eRow.symm row).1.2.2.1 (eRow.symm row).1.2.2.2)
          (hsum (eRow.symm row).1.1)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Pi.zero_apply, M, Matrix.of_apply]
        simp only [kgb, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul] at hval
        rw [show (((0 : kbT F).coeff _).coeff _).coeff _ = 0 from by simp] at hval
        rw [← hval]
        apply Finset.sum_congr rfl; intro col _
        change φ (kgb (outParam (eRow.symm row).1.1 (eCol.symm col)) _ _ _) * v col =
          v col * kgb (kel φ (outParam (eRow.symm row).1.1 (eCol.symm col))) _ _ _
        rw [kcr]; ring
    rw [hmulVec_iff]
    have hstep (r : Fin (g + 1)) :
        (∑ col : Fin BasisIdx.card, v col • kel φ (outParam r (eCol.symm col)) = 0) ↔
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ (Lpole - 2*r.1)) : ftH (kbN F)) ∣
            fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F) := by
      have hH_F_monic := hH_F_monic (Lpole - 2*r.1)
      have hH_seed_monic := hH_seed_monic (Lpole - 2*r.1)
      let toJet : kbT F →+* ftH (kbN F) :=
        MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (kbN F)))
      have htoJet_inj : Function.Injective toJet :=
        MvPolynomial.map_injective _ (Polynomial.map_injective _ (IsFractionRing.injective (Seed F) (kbN F)))
      have hH_jet : (H_F ^ (Lpole - 2*r.1)).map (algebraMap (Seed F) (kbN F)) =
          ((H_param.map φ).map (algebraMap F (kbN F))) ^ (Lpole - 2*r.1) := by
        rw [Polynomial.map_pow]
        congr 1
        simp only [H_F, H_seed, Polynomial.map_map]
        apply congrArg (fun ψ : Parameter →+* kbN F => H_param.map ψ)
        apply RingHom.ext; intro x
        simp only [RingHom.comp_apply, MvPolynomial.map_C]
        rw [IsScalarTower.algebraMap_apply F (Seed F) (kbN F), MvPolynomial.algebraMap_eq]
      have hterm_jet (col : Fin BasisIdx.card) :
          toJet (kel φ (kcm Dcap H_seed BL.num BL.den
              (kge i r.1 (basisParam (eCol.symm col))))) =
            MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)) *
              fuv (H_param.map φ) (liftAt φ BL.num BL.den)
                (kgd i r.1 (basisField F (eCol.symm col))) := by
        have hcomp : toJet.comp (kel φ) = MvPolynomial.map (Polynomial.mapRingHom (kfU φ)) := by
          apply MvPolynomial.ringHom_ext
          · intro p
            simp only [RingHom.comp_apply, toJet, kel, MvPolynomial.map_C,
              Polynomial.coe_mapRingHom, Polynomial.map_map]; rfl
          · intro j; simp [toJet, kel]
        rw [← RingHom.comp_apply, hcomp, kem φ Dcap H_param BL.num BL.den hden]
        · rw [keo, hmap_basis, kgf]
        · intro e he
          have hmem := (eCol.symm col).2
          simp only [BasisIdx, Finset.mem_product, kes, ftm] at hmem
          by_cases heq : e = (eCol.symm col).1.1
          · subst heq; exact hmem.1.1
          · exfalso
            have h0 : (kge i r.1 (basisParam (eCol.symm col))).coeff e = 0 := by
              apply Polynomial.ext; intro a
              rw [kcv]
              have : (basisParam (eCol.symm col)).coeff e = 0 := by
                simp [basisParam, MvPolynomial.coeff_monomial, Ne.symm heq]
              rw [this, Polynomial.coeff_zero, map_zero]
            exact MvPolynomial.mem_support_iff.mp he h0
      have hsum_mod :
          ∑ col : Fin BasisIdx.card, v col • kel φ (outParam r (eCol.symm col)) =
            keK (H_F ^ (Lpole - 2*r.1))
              (∑ col : Fin BasisIdx.card,
                v col • kel φ (kcm Dcap H_seed BL.num BL.den
                  (kge i r.1 (basisParam (eCol.symm col))))) := by
        have hmod_sum : ∀ (S : Finset (Fin BasisIdx.card)) (f : Fin BasisIdx.card → kbT F),
            keK (H_F ^ (Lpole - 2*r.1)) (∑ x ∈ S, f x) = ∑ x ∈ S, keK (H_F ^ (Lpole - 2*r.1)) (f x) := by
          intro S f; induction S using Finset.induction_on with
          | empty => simp [keK]
          | insert x S hx ih => rw [Finset.sum_insert hx, keL _ hH_F_monic, ih, Finset.sum_insert hx]
        rw [hmod_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [keM _ hH_F_monic]
        congr 1
        dsimp only [outParam]
        rw [ken φ (H_seed ^ (Lpole - 2*r.1)) hH_seed_monic, Polynomial.map_pow]
      set W_F : kbT F :=
        ∑ col : Fin BasisIdx.card,
          v col • kel φ (kcm Dcap H_seed BL.num BL.den
            (kge i r.1 (basisParam (eCol.symm col))))
      have hW_jet : toJet W_F =
          MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)) *
            fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F) := by
        have hsmul_toJet (c : F) (X0 : kbT F) : toJet (c • X0) = c • toJet X0 := by
          apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
          simp only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
            MvPolynomial.coeff_smul, Polynomial.coeff_smul]
          rw [MvPolynomial.smul_eq_C_mul, map_mul, Algebra.smul_def]
          congr 1
        dsimp only [W_F, P_F]
        rw [map_sum, map_sum, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [hsmul_toJet, hterm_jet, map_smul, map_smul, mul_smul_comm]
      rw [hsum_mod]
      have hdF_ne : kfU φ BL.den ^ Dcap ≠ 0 :=
        pow_ne_zero Dcap (kfV φ hden)
      constructor
      · intro hmod0
        have hdvd_W : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ (Lpole - 2*r.1)) :
            ftH (kbN F)) ∣ toJet W_F := by
          have hcoeff : ∀ e, ((H_param.map φ).map (algebraMap F (kbN F))) ^ (Lpole - 2*r.1) ∣ (toJet W_F).coeff e := by
            intro e
            have he0 : W_F.coeff e %ₘ (H_F ^ (Lpole - 2*r.1)) = 0 := by
              have := congrArg (fun X0 : kbT F => X0.coeff e) hmod0
              rwa [kcs _ hH_F_monic, AddMonoidAlgebra.coeff_zero] at this
            have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hH_F_monic).mp he0
            have hm := map_dvd (Polynomial.mapRingHom (algebraMap (Seed F) (kbN F))) hd
            simpa only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, hH_jet] using hm
          let Hp := ((H_param.map φ).map (algebraMap F (kbN F))) ^ (Lpole - 2*r.1)
          have hHp_monic : Hp.Monic := (((keR hlo D i).monic.map φ).map _).pow (Lpole - 2*r.1)
          refine ⟨∑ e ∈ (toJet W_F).support, MvPolynomial.monomial e ((toJet W_F).coeff e /ₘ Hp), ?_⟩
          apply MvPolynomial.ext; intro e
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
          split_ifs with he
          · have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr (hcoeff e)
            have hdiv := Polynomial.modByMonic_add_div ((toJet W_F).coeff e) Hp
            rw [hrem, zero_add] at hdiv; exact hdiv.symm
          · simp [show (toJet W_F).coeff e = 0 by simpa using he]
        rw [hW_jet] at hdvd_W
        obtain ⟨Q0, hQ0⟩ := hdvd_W
        refine ⟨MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) * Q0, ?_⟩
        have hmul := congrArg (fun X0 : ftH (kbN F) =>
          MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) * X0) hQ0
        have hinv : (MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) : ftH (kbN F)) *
            MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)) = 1 := by
          rw [← map_mul MvPolynomial.C, ← map_mul Polynomial.C, inv_mul_cancel₀ hdF_ne, map_one, map_one]
        calc fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F)
            = 1 * fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F) := (one_mul _).symm
          _ = MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)) *
                  fuv (H_param.map φ) (liftAt φ BL.num BL.den) (kgd i r.1 P_F)) := by
              rw [← mul_assoc, hinv]
          _ = MvPolynomial.C (Polynomial.C (kfU φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ (Lpole - 2*r.1)) * Q0) := hmul
          _ = _ := by ring
      · intro hdvd
        apply MvPolynomial.ext; intro e
        rw [kcs _ hH_F_monic, show (0 : kbT F).coeff e = 0 from by simp]
        apply Polynomial.map_injective (algebraMap (Seed F) (kbN F))
          (IsFractionRing.injective (Seed F) (kbN F))
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hH_F_monic, hH_jet]
        have hHp_monic : (((H_param.map φ).map (algebraMap F (kbN F))) ^ (Lpole - 2*r.1)).Monic :=
          (((keR hlo D i).monic.map φ).map _).pow (Lpole - 2*r.1)
        apply (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr
        have hd2 : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (kbN F))) ^ (Lpole - 2*r.1)) :
            ftH (kbN F)) ∣ toJet W_F := by
          rw [hW_jet]; exact dvd_mul_of_dvd_right hdvd _
        obtain ⟨Q0, hQ0⟩ := hd2
        have hc := congrArg (fun X0 : ftH (kbN F) => X0.coeff e) hQ0
        rw [MvPolynomial.coeff_C_mul] at hc
        change ((toJet W_F).coeff e) = _ at hc
        change _ ∣ (toJet W_F).coeff e
        rw [hc]; exact dvd_mul_right _ _
    constructor
    · intro h r hr; exact (hstep ⟨r, by omega⟩).mp (h ⟨r, by omega⟩)
    · intro h r; exact (hstep r).mpr (h r.1 (by omega))
  let toSlice (F : Type) [Field F] : (Fin BasisIdx.card → F) →ₗ[F] kbP F i B (h * Lpole) Dcap w t₀ u :=
    { toFun := fun v => ⟨∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col), by
        refine Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _ ?_
        intro e a s hne
        have hx := (eCol.symm col).2
        simp only [BasisIdx, Finset.mem_product, kes, Finset.mem_range] at hx
        simp only [kgb, basisField, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h1
        · subst h1
          rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hne
          split_ifs at hne with h2
          · subst h2
            rw [MvPolynomial.coeff_monomial] at hne
            split_ifs at hne with h3
            · subst h3; exact ⟨hx.1, hx.2.1, by simp; omega, Finsupp.single_eq_of_ne hoth_ne⟩
            · exact (hne rfl).elim
          · simp at hne
        · simp at hne⟩
      map_add' := fun v1 v2 => by
        apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply Subtype.ext; simp [Finset.smul_sum, smul_smul] }
  have htoSlice_inj (F : Type) [Field F] : Function.Injective (toSlice F) := by
    intro v1 v2 hv
    funext col
    have hval := congrArg (fun P : kbP F i B (h * Lpole) Dcap w t₀ u =>
      kgb P.1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
        (Finsupp.single i (eCol.symm col).1.2.2)) hv
    have hcoeff (v : Fin BasisIdx.card → F) :
        kgb (toSlice F v).1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
          (Finsupp.single i (eCol.symm col).1.2.2) = v col := by
      simp only [toSlice, LinearMap.coe_mk, AddHom.coe_mk, kgb, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
      rw [Finset.sum_eq_single col]
      · simp [basisField]
      · intro col' _ hne
        by_cases h1 : (eCol.symm col').1.1 = (eCol.symm col).1.1
        · by_cases h2 : (eCol.symm col').1.2.1 = (eCol.symm col).1.2.1
          · have h3 : Finsupp.single i (eCol.symm col').1.2.2 ≠ Finsupp.single i (eCol.symm col).1.2.2 := by
              intro heq
              have h3' := congrArg (fun f : Exponent => f i) heq
              simp only [Finsupp.single_eq_same] at h3'
              exact hne (eCol.symm.injective (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3'))))
            simp [basisField, h1, h2, h3]
          · simp [basisField, h1, h2]
        · simp [basisField, h1]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hcoeff v1, hcoeff v2] at hval; exact hval
  have hBasis_card : BasisIdx.card = (B + 1) * (h * Lpole) * fup Dcap w t₀ u := by
    simp only [BasisIdx, Finset.card_product, kce, Finset.card_range]; ring
  have htoSlice_bij (F : Type) [Field F] : Function.Bijective (toSlice F) := by
    haveI : Module.Finite F (kbP F i B (h * Lpole) Dcap w t₀ u) :=
      (fuo F i B (h * Lpole) Dcap w t₀ u).1
    refine ⟨htoSlice_inj F, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (htoSlice_inj F), Module.finrank_fin_fun,
      (fuo F i B (h * Lpole) Dcap w t₀ u).2, hBasis_card]
  have hspec_ker : Module.finrank L (LinearMap.ker (M.map kgn).mulVecLin) ≤
      Module.finrank L (kbP L i B (h * Lpole) Dcap w t₀ u ⊓
        kgM Crt i Lpole g : Submodule L dZ1) := by
    haveI : Module.Finite L (kbP L i B (h * Lpole) Dcap w t₀ u) :=
      (fuo L i B (h * Lpole) Dcap w t₀ u).1
    haveI : Module.Finite L (kbP L i B (h * Lpole) Dcap w t₀ u ⊓
        kgM Crt i Lpole g : Submodule L dZ1) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    let incl : LinearMap.ker (M.map kgn).mulVecLin →ₗ[L]
        (kbP L i B (h * Lpole) Dcap w t₀ u ⊓
          kgM Crt i Lpole g : Submodule L dZ1) :=
      { toFun := fun v => ⟨(toSlice L v.1).1, (toSlice L v.1).2, fun r hr => by
          have hv := (hker_iff L kgn BL.kgl v.1).mp (LinearMap.mem_ker.mp v.2) r hr
          rw [keS, BL.kgm, ← kgg] at hv
          exact hv⟩
        map_add' := fun x y => by
          apply Subtype.ext
          change (toSlice L (x.1 + y.1)).1 = (toSlice L x.1).1 + (toSlice L y.1).1
          rw [map_add]; rfl
        map_smul' := fun c x => by
          apply Subtype.ext
          change (toSlice L (c • x.1)).1 = c • (toSlice L x.1).1
          rw [map_smul]; rfl }
    have hinj : Function.Injective incl := fun x y hxy =>
      Subtype.ext (htoSlice_inj L (Subtype.ext (congrArg
        (fun z : (kbP L i B (h * Lpole) Dcap w t₀ u ⊓
          kgM Crt i Lpole g : Submodule L dZ1) => (z : dZ1)) hxy)))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hgen_ker : h * K_low ≤
      Module.finrank kbC (LinearMap.ker (M.map genericPoint).mulVecLin) := by
    obtain ⟨α, hα_inj, hα_prod, hα_root⟩ := kdw hlo hhi D i
    let crtMap : kbP kbC i B (h * Lpole) Dcap w t₀ u →ₗ[kbC]
        (Fin h → kbP kbC i B Lpole Dcap w t₀ u) :=
      LinearMap.pi fun t_idx =>
        { toFun := fun P => ⟨keN Lpole (kf4 (α t_idx) P.1), fun e a s hnz => by
            simp only [kgb, kct] at hnz
            split_ifs at hnz with hlt
            ·
              have hne_coeff : (((kf4 (α t_idx) P.1).coeff e).coeff a).coeff s ≠ 0 := hnz
              have hP_supp : ftm Dcap w t₀ u e ∧ s i ≤ B ∧ s (ke9 i) = 0 := by
                have hP_e : ∃ b, kgb P.1 e b s ≠ 0 := by
                  by_contra h0; push Not at h0
                  apply hne_coeff
                  have hzero : ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff a).coeff s = 0 := by
                    rw [(P.1.coeff e).as_sum_support, map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
                    apply Finset.sum_eq_zero; intro b _
                    have hmon : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b ((P.1.coeff e).coeff b)) =
                        Polynomial.C ((P.1.coeff e).coeff b) * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                        map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                        Polynomial.taylor_C, Polynomial.taylor_X]
                    rw [hmon, Polynomial.coeff_C_mul]
                    have hc_const : ∃ c0 : kbC,
                        (((Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx) : Seed kbC)) ^ b).coeff a) =
                          MvPolynomial.C c0 := by
                      rw [add_pow, Polynomial.finsetSum_coeff]
                      by_cases hab : a ≤ b
                      · refine ⟨(b.choose a : kbC) * (α t_idx) ^ (b - a), ?_⟩
                        rw [Finset.sum_eq_single a]
                        · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                            ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C]; ring_nf
                        · intro j _ hja
                          rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul']
                          split_ifs with hja'
                          · rw [Polynomial.coeff_C, if_neg (by omega)]
                          · rfl
                        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                      · refine ⟨0, ?_⟩
                        rw [map_zero]; apply Finset.sum_eq_zero; intro j hj
                        rw [Finset.mem_range] at hj
                        rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                          Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                    obtain ⟨c0, hc0⟩ := hc_const
                    rw [hc0, mul_comm, MvPolynomial.coeff_C_mul, show ((P.1.coeff e).coeff b).coeff s = 0 from h0 b, mul_zero]
                  exact hzero
                obtain ⟨b, hb⟩ := hP_e
                have hp := P.2 e b s hb
                exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
              exact ⟨hP_supp.1, hlt, hP_supp.2.1, hP_supp.2.2⟩
            · simp at hnz⟩
          map_add' := fun P Q => by apply Subtype.ext; simp [map_add]
          map_smul' := fun c P => by apply Subtype.ext; simp [map_smul] }
    have hcrt_inj : Function.Injective crtMap := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      apply Subtype.ext
      apply MvPolynomial.ext; intro e
      apply Polynomial.ext; intro a
      apply MvPolynomial.ext; intro s
      change kgb P.1 e a s = 0
      let f : Polynomial kbC := (P.1.coeff e).map (MvPolynomial.eval₂Hom (RingHom.id kbC) fun _ => 0)
      let coeffS : Polynomial (Seed kbC) →ₗ[kbC] Polynomial kbC :=
        { toFun := fun q => ∑ b ∈ q.support, Polynomial.monomial b ((q.coeff b).coeff s)
          map_add' := fun q1 q2 => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_add]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q1.support <;> by_cases h2 : b ∈ q2.support <;> by_cases h12 : b ∈ (q1 + q2).support <;>
              simp_all [Polynomial.notMem_support_iff]
            have h0 := congrArg (fun p : Seed kbC => p.coeff s) h12
            simpa [MvPolynomial.coeff_add] using h0.symm
          map_smul' := fun c q => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
              Polynomial.coeff_smul, RingHom.id_apply, smul_eq_mul]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q.support <;> by_cases h2 : b ∈ (c • q).support <;>
              simp_all [Polynomial.notMem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] }
      have hcoeffS_coeff (q : Polynomial (Seed kbC)) (b : ℕ) :
          (coeffS q).coeff b = (q.coeff b).coeff s := by
        simp only [coeffS, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
        split_ifs with hb
        · rfl
        · rw [Polynomial.notMem_support_iff.mp hb]; simp
      set q0 : Polynomial kbC := coeffS (P.1.coeff e)
      have hq0_deg : ∀ b, h * Lpole ≤ b → q0.coeff b = 0 := by
        intro b hb
        rw [hcoeffS_coeff]
        by_contra hnz
        exact not_lt_of_ge hb (P.2 e b s hnz).2.1
      have hdvd_each : ∀ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole ∣ q0 := by
        intro t_idx
        have ht0 := congrFun hP t_idx
        have hmod0 : keN Lpole (kf4 (α t_idx) P.1) = 0 := congrArg Subtype.val ht0
        have htay_q0 : ∀ k < Lpole, (Polynomial.taylor (α t_idx) q0).coeff k = 0 := by
          intro k hk
          have hck := congrArg (fun X0 : kbT kbC => ((X0.coeff e).coeff k).coeff s) hmod0
          simp only [kct, if_pos hk] at hck
          have h00 : (((0 : kbT kbC).coeff e).coeff k).coeff s = 0 := by simp
          rw [h00] at hck
          have heq : (Polynomial.taylor (α t_idx) q0).coeff k =
              ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff k).coeff s := by
            have hcoeffS_tay : coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)) =
                Polynomial.taylor (α t_idx) q0 := by
              have hmon (b : ℕ) (v : Seed kbC) :
                  coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v)) =
                    Polynomial.taylor (α t_idx) (coeffS (Polynomial.monomial b v)) := by
                apply Polynomial.ext; intro j
                rw [hcoeffS_coeff]
                have hm1 : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v) =
                    Polynomial.C v * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                have hm2 : coeffS (Polynomial.monomial b v) = Polynomial.monomial b (v.coeff s) := by
                  apply Polynomial.ext; intro l
                  rw [hcoeffS_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
                  by_cases hbl : b = l <;> simp [hbl]
                have hm3 : Polynomial.taylor (α t_idx) (Polynomial.monomial b (v.coeff s)) =
                    Polynomial.C (v.coeff s) * (Polynomial.X + Polynomial.C (α t_idx)) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                rw [hm1, hm2, hm3, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                  add_pow, add_pow, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
                by_cases hjb : j ≤ b
                · rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                  · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C,
                      mul_comm v, MvPolynomial.coeff_C_mul]; ring
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
                  · simp
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
              conv_lhs => rw [(P.1.coeff e).as_sum_support, map_sum, map_sum]
              conv_rhs => rw [show q0 = coeffS (P.1.coeff e) from rfl, (P.1.coeff e).as_sum_support, map_sum, map_sum]
              exact Finset.sum_congr rfl fun b _ => hmon b _
            rw [← hcoeffS_tay, hcoeffS_coeff]
          rw [heq]; exact hck
        have hdvd_X : Polynomial.X ^ Lpole ∣ Polynomial.taylor (α t_idx) q0 := by
          rw [Polynomial.X_pow_dvd_iff]; exact htay_q0
        have h1 := map_dvd (Polynomial.taylorAlgHom (R := kbC) (-(α t_idx))).toRingHom hdvd_X
        simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.taylorAlgHom_apply,
          map_pow, Polynomial.taylor_X, map_neg, sub_eq_add_neg, Polynomial.taylor_taylor,
          neg_add_cancel, Polynomial.taylor_zero] using h1
      have hdvd_prod : (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole) ∣ q0 := by
        apply Finset.prod_dvd_of_coprime
        · intro t1 _ t2 _ hne
          apply IsCoprime.pow
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (hα_inj h))))
        · intro t_idx _; exact hdvd_each t_idx
      have hpow_prod : ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole =
          (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx))) ^ Lpole := Finset.prod_pow _ _ _
      rw [hpow_prod, ← hα_prod] at hdvd_prod
      have hq0_zero : q0 = 0 := by
        by_contra hqne
        have hdeg_le : ((kdv D i) ^ Lpole).natDegree ≤ q0.natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd_prod hqne
        have hdeg_H : ((kdv D i) ^ Lpole).natDegree = h * Lpole := by
          rw [Polynomial.natDegree_pow, ((keR hlo D i).monic.natDegree_map _).trans
            (keR hlo D i).natDegree_eq, mul_comm]
        have hlt : q0.natDegree < h * Lpole := by
          by_contra hge; push Not at hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hqne (hq0_deg q0.natDegree hge)
        omega
      have hc := congrArg (fun f : Polynomial kbC => f.coeff a) hq0_zero
      rwa [hcoeffS_coeff, Polynomial.coeff_zero] at hc
    have hcrt_bij : Function.Bijective crtMap := by
      haveI : Module.Finite kbC (kbP kbC i B (h * Lpole) Dcap w t₀ u) :=
        (fuo kbC i B (h * Lpole) Dcap w t₀ u).1
      haveI : Module.Finite kbC (kbP kbC i B Lpole Dcap w t₀ u) :=
        (fuo kbC i B Lpole Dcap w t₀ u).1
      apply kee crtMap hcrt_inj
      rw [(fuo kbC i B (h * Lpole) Dcap w t₀ u).2,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, (fuo kbC i B Lpole Dcap w t₀ u).2]
      ring
    let K_at (t_idx : Fin h) : Submodule kbC (kbP kbC i B Lpole Dcap w t₀ u) :=
      kbS kbC i B Lpole Dcap w t₀ u g
        (-((D.offset i).map kcC).eval (α t_idx))
        (((D.constant i).map kcC).eval (α t_idx))
        (((D.slope i).map kcC).eval (α t_idx))
    let K_prod : Submodule kbC (Fin h → kbP kbC i B Lpole Dcap w t₀ u) :=
      Submodule.pi Set.univ fun t_idx => K_at t_idx
    let crtEquiv := LinearEquiv.ofBijective crtMap hcrt_bij
    let sliceEquiv := LinearEquiv.ofBijective (toSlice kbC) (htoSlice_bij kbC)
    let K_pre : Submodule kbC (Fin BasisIdx.card → kbC) :=
      K_prod.comap (crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap)
    have hK_le : K_pre ≤ LinearMap.ker (M.map genericPoint).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, hker_iff kbC genericPoint (kdz BL.kgl) v]
      intro r hr
      set P_F := (toSlice kbC v).1
      have hdvd_t (t_idx : Fin h) :
          (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap kbC (kbN kbC) (α t_idx))) ^ (Lpole - 2*r) :
              Polynomial (kbN kbC)) : ftH (kbN kbC)) ∣
            fuv (kdv D i) (liftAt genericPoint BL.num BL.den) (kgd i r P_F) := by
        have hker_mod := hv t_idx (Set.mem_univ _) r hr
        have hker_full : (MvPolynomial.C (Polynomial.X ^ (Lpole - 2*r) : Polynomial (kbN kbC)) :
              ftH (kbN kbC)) ∣
            fuv Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
                (((D.constant i).map kcC).eval (α t_idx))
                (((D.slope i).map kcC).eval (α t_idx))))
              (kf4 (α t_idx) (kgd i r P_F)) := by
          rw [kf5]
          have hsub := kcY Lpole (kf4 (α t_idx) P_F)
          have hsub_hasse : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed kbC)) :
                kbT kbC) ∣
              (kgd i r (kf4 (α t_idx) P_F) -
                kgd i r (keN Lpole (kf4 (α t_idx) P_F))) := by
            rw [← map_sub]
            obtain ⟨W0, hW0⟩ := hsub
            refine ⟨kgd i r W0, ?_⟩
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
            rw [kcu, hW0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
              Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
            split_ifs
            · rw [kcu]
            · rw [map_zero]
          have hsub_fwd := map_dvd (fuv Polynomial.X
            (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
              (((D.constant i).map kcC).eval (α t_idx))
              (((D.slope i).map kcC).eval (α t_idx))))).toRingHom hsub_hasse
          have hC_X : fuv Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
                (((D.constant i).map kcC).eval (α t_idx))
                (((D.slope i).map kcC).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed kbC))) =
              MvPolynomial.C (Polynomial.X ^ Lpole) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _
            rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom,
              Polynomial.map_pow, Polynomial.map_X]
          change fuv Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
                (((D.constant i).map kcC).eval (α t_idx))
                (((D.slope i).map kcC).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed kbC))) ∣
            fuv Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map kcC).eval (α t_idx))
                (((D.constant i).map kcC).eval (α t_idx))
                (((D.slope i).map kcC).eval (α t_idx))))
              (kgd i r (kf4 (α t_idx) P_F) -
                kgd i r (keN Lpole (kf4 (α t_idx) P_F))) at hsub_fwd
          rw [hC_X, map_sub] at hsub_fwd
          have hcrt_val : ((crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap) v t_idx).1 =
              keN Lpole (kf4 (α t_idx) P_F) := rfl
          rw [hcrt_val] at hker_mod
          have hsmall : (MvPolynomial.C (Polynomial.X ^ (Lpole-2*r) : Polynomial (kbN kbC)) :
              ftH (kbN kbC)) ∣ MvPolynomial.C (Polynomial.X ^ Lpole) :=
            map_dvd MvPolynomial.C (pow_dvd_pow Polynomial.X (Nat.sub_le _ _))
          have hadd := dvd_add (dvd_trans hsmall hsub_fwd) hker_mod
          simpa [sub_add_cancel] using hadd
        exact kdl (α t_idx) (Lpole - 2*r) (kdv D i)
          (liftAt genericPoint BL.num BL.den)
          (residue i (-((D.offset i).map kcC).eval (α t_idx))
            (((D.constant i).map kcC).eval (α t_idx))
            (((D.slope i).map kcC).eval (α t_idx)))
          (hα_root t_idx)
          (kdy hlo D Crt i (α t_idx) (hα_root t_idx)
            (kcD hlo D i (hα_root t_idx)))
          (kgd i r P_F) hker_full
      have hprod_map : ((kdv D i).map (algebraMap kbC (kbN kbC))) ^ (Lpole - 2*r) =
          ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (algebraMap kbC (kbN kbC) (α t_idx))) ^ (Lpole - 2*r) := by
        rw [hα_prod, Polynomial.map_prod, ← Finset.prod_pow]
        apply Finset.prod_congr rfl; intro t_idx _
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change (MvPolynomial.C (((kdv D i).map (algebraMap kbC (kbN kbC))) ^ (Lpole - 2*r))) ∣ _
      rw [hprod_map, map_prod]
      apply Finset.prod_dvd_of_coprime
      · intro t1 _ t2 _ hne
        have hne' : algebraMap kbC (kbN kbC) (α t1) ≠
            algebraMap kbC (kbN kbC) (α t2) :=
          fun h => hne (hα_inj ((algebraMap kbC (kbN kbC)).injective h))
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne'))).pow.map MvPolynomial.C
      · intro t_idx _; exact hdvd_t t_idx
    haveI : Module.Finite kbC (kbP kbC i B Lpole Dcap w t₀ u) :=
      (fuo kbC i B Lpole Dcap w t₀ u).1
    haveI : Module.Finite kbC (Fin h → kbP kbC i B Lpole Dcap w t₀ u) :=
      Module.Finite.pi
    have hK_dim : Module.finrank kbC K_pre = Module.finrank kbC K_prod := by
      let eAll := sliceEquiv.trans crtEquiv
      let eqvPre : K_pre ≃ₗ[kbC] K_prod :=
        { toFun := fun x => ⟨eAll x.1, x.2⟩
          invFun := fun y => ⟨eAll.symm y.1, by
            change eAll (eAll.symm y.1) ∈ K_prod
            simpa using y.2⟩
          left_inv := fun x => Subtype.ext (eAll.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eAll.apply_symm_apply y.1)
          map_add' := fun x y => Subtype.ext (map_add eAll x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul eAll c x.1) }
      exact eqvPre.finrank_eq
    have hKprod_dim : Module.finrank kbC K_prod =
        ∑ t_idx : Fin h, Module.finrank kbC (K_at t_idx) := by
      let eqv : K_prod ≃ₗ[kbC] (∀ t_idx : Fin h, K_at t_idx) :=
        { toFun := fun x t_idx => ⟨x.1 t_idx, x.2 t_idx (Set.mem_univ _)⟩
          invFun := fun f => ⟨fun t_idx => (f t_idx).1, fun t_idx _ => (f t_idx).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : ∀ t_idx : Fin h, Module.Finite kbC (K_at t_idx) := fun t_idx =>
        Module.Finite.of_injective (K_at t_idx).subtype Subtype.val_injective
      rw [eqv.finrank_eq, Module.finrank_pi_fintype]
    have hsum_ge : h * K_low ≤
        ∑ t_idx : Fin h, Module.finrank kbC (K_at t_idx) := by
      calc h * K_low
          = ∑ _t_idx : Fin h, K_low := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ t_idx : Fin h, Module.finrank kbC (K_at t_idx) :=
            Finset.sum_le_sum fun t_idx _ =>
              hK _ _ _ (kcD hlo D i (hα_root t_idx))
    have hle_ker : Module.finrank kbC K_pre ≤
        Module.finrank kbC (LinearMap.ker (M.map genericPoint).mulVecLin) :=
      Submodule.finrank_mono hK_le
    omega
  have hrank_le : (M.map kgn).rank ≤ (M.map genericPoint).rank :=
    kbE.kgp M
  have hspec_rn := kdk (M.map kgn)
  have hgen_rn := kdk (M.map genericPoint)
  have hslice_dim := (fuo L i B (h * Lpole) Dcap w t₀ u).2
  have hle_sub : K_low ≤ (B + 1) * Lpole * fup Dcap w t₀ u := by
    have h1 : h * K_low ≤ h * ((B + 1) * Lpole * fup Dcap w t₀ u) := by
      have : BasisIdx.card = h * ((B + 1) * Lpole * fup Dcap w t₀ u) := by rw [hBasis_card]; ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 hlo
  have hmul_sub : h * ((B + 1) * Lpole * fup Dcap w t₀ u - K_low) =
      BasisIdx.card - h * K_low := by
    rw [Nat.mul_sub, hBasis_card]; congr 1; ring
  omega
set_option maxSynthPendingDepth 16 in
theorem kgY
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(D:dZ0 h)(Crt:dZR D)
  (i:Fin 2)(B Lpole Dcap w:ℕ)(t₀:ℕ)(u g:ℕ):
  Module.finrank L (kbP L i B (h*Lpole) Dcap w t₀ u) ≤
   h*((B+1)*Lpole*fup Dcap w t₀ u -
    ((B+1)*kg0 Dcap w t₀ u Lpole g-kgP Dcap w t₀ u Lpole g)) +
   Module.finrank L
    (kbP L i B (h*Lpole) Dcap w t₀ u ⊓
     kgM Crt i Lpole g:Submodule L dZ1):=
 kgZ hlo hhi D Crt i B Lpole Dcap w t₀ u g
  ((B+1)*kg0 Dcap w t₀ u Lpole g-kgP Dcap w t₀ u Lpole g)
  (fun a b c' hb=>kg5 kbC i B Lpole Dcap w t₀ u g a b c' hb)
end
end dRo.dRq
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
section
section
namespace dRo.dRq
noncomputable section
open Polynomial MvPolynomial Finset
open K1 (I K p node)
open a6C (L a7X)
open dZW (ftJ SeedField dZ0 dZR kfk d0b kfX kbG kfL ke9 kfW)
open kbE (Parameter kbC Seed kbN Exponent kgn genericPoint liftAt residue)
open kbF (kbA kb6 keQ keS keR fyV kcC kdv kcP kcD kdz kdx other_invol kgz kgo kfU kfV)
open dZX.dZY (dZ1 fuu kbT ftH hasse2 kdH kdI kdJ kdL kdK ftU ft0 ftM ftL ft7 kc7 kc6 kgc kco kfT kb1 kdn)
open dRo.dRr (ftm ftI ftK ftx fup fuq fur khc)
open scoped Polynomial BigOperators
set_option maxSynthPendingDepth 16 in
theorem kgN
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(D:dZ0 h)(Crt:dZR D)
  (i:Fin 2)(Lpole Dcap w:ℕ)(t₀:ℕ)(u g A₀ A₁:ℕ)
  {U:Submodule L dZ1} [Module.Finite L U]
  (hU:U≤ftK Dcap w t₀ u A₀ A₁):
  let A_act:=if i=0 then A₀ else A₁
  let A_oth:=if i=0 then A₁ else A₀
  Module.finrank L U ≤
   (A_oth+1)*h*((A_act+1)*Lpole*fup Dcap w t₀ u -
    ((A_act+1)*kg0 Dcap w t₀ u Lpole g-kgP Dcap w t₀ u Lpole g)) +
   Module.finrank L (U⊓kgL Crt i Lpole g:Submodule L dZ1):=by
 classical
 dsimp only
 set A_act:=if i=0 then A₀ else A₁
 set A_oth:=if i=0 then A₁ else A₀
 have hrect_bounds (s:Exponent) (hs:ftI A₀ A₁ s):s i≤A_act∧s (ke9 i)≤A_oth:=by
  fin_cases i
  · simpa[A_act,A_oth,ke9,ftI] using hs
  · simp only[A_act,A_oth,ke9,ftI] at hs ⊢;exact⟨hs.2,hs.1⟩
 let H_pow:Polynomial ftJ:=((D.block i).map MvPolynomial.C)^Lpole
 have hH_pow_monic:H_pow.Monic:=((D.monic i).map MvPolynomial.C).pow Lpole
 have hH_pow_deg:H_pow.natDegree=h*Lpole:=by
  rw[Polynomial.natDegree_pow,((D.monic i).natDegree_map MvPolynomial.C).trans (D.degree i),mul_comm]
 let Slice:=kbP L i A_act (h*Lpole) Dcap w t₀ u
 let KerSlice:Submodule L Slice:=
  (Slice⊓kgM Crt i Lpole g:Submodule L dZ1).comap Slice.subtype
 let sliceMap (m:Fin (A_oth+1)):U →ₗ[L] Slice:=
  { toFun:=fun P=>⟨keK H_pow (kfa i m.1 P.1),fun e a s hnz=>by
     rw[kgb,kcs H_pow hH_pow_monic] at hnz
     have ha:a<h*Lpole:=by
      by_contra hge;push Not at hge
      apply hnz
      have hlt:=Polynomial.degree_modByMonic_lt ((kfa i m.1 P.1).coeff e) hH_pow_monic
      have h0:((kfa i m.1 P.1).coeff e %ₘ H_pow).coeff a=0:=by
       by_cases hm0:(kfa i m.1 P.1).coeff e %ₘ H_pow=0
       · simp[hm0]
       · apply Polynomial.coeff_eq_zero_of_natDegree_lt
         rw[Polynomial.degree_eq_natDegree hm0,Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero,
          hH_pow_deg] at hlt
         have hlt':((kfa i m.1 P.1).coeff e %ₘ H_pow).natDegree<h*Lpole:=by
          exact_mod_cast hlt
         omega
      rw[h0,MvPolynomial.coeff_zero];rfl
     have hP_e:ftm Dcap w t₀ u e:=by
      by_contra hnot
      apply hnz
      have he0:(kfa i m.1 P.1).coeff e=0:=by
       apply Polynomial.ext;intro b;apply MvPolynomial.ext;intro u0
       change ftM (kfa i m.1 P.1) e b u0=0
       rw[kcn]
       split_ifs
       · exact hU P.2 e b _ (fun hc=>hnot hc.1)
       · rfl
      rw[he0,Polynomial.zero_modByMonic,Polynomial.coeff_zero,MvPolynomial.coeff_zero];rfl
     have hs_ok:s i≤A_act∧s (ke9 i)=0:=by
      by_contra hnot
      apply hnz
      have hzero_coeff (q:Polynomial ftJ) (hq:∀b,(q.coeff b).coeff s=0):
        ((q %ₘ H_pow).coeff a).coeff s=0:=by
       let evS:Polynomial ftJ →ₗ[L] Polynomial L:=
        { toFun:=fun r=> ∑b∈r.support,Polynomial.monomial b ((r.coeff b).coeff s)
          map_add':=fun r1 r2=>by
           apply Polynomial.ext;intro b
           have hterm (r:Polynomial ftJ):
             (∑x∈r.support,Polynomial.monomial x ((r.coeff x).coeff s)).coeff b=(r.coeff b).coeff s:=by
            rw[Polynomial.finsetSum_coeff]
            simp_rw [Polynomial.coeff_monomial,Finsupp.single_apply]
            rw[Finset.sum_ite_eq']
            split_ifs with hb
            · rfl
            · rw[Polynomial.notMem_support_iff.mp hb,show(0:ftJ).coeff s=0 from by simp]
           rw[Polynomial.coeff_add,hterm (r1+r2),hterm r1,hterm r2,
            Polynomial.coeff_add,MvPolynomial.coeff_add]
          map_smul':=fun c r=>by
           apply Polynomial.ext;intro b
           have hterm (q0:Polynomial ftJ):
             (∑x∈q0.support,Polynomial.monomial x ((q0.coeff x).coeff s)).coeff b=(q0.coeff b).coeff s:=by
            rw[Polynomial.finsetSum_coeff]
            simp_rw [Polynomial.coeff_monomial,Finsupp.single_apply]
            rw[Finset.sum_ite_eq']
            split_ifs with hb
            · rfl
            · rw[Polynomial.notMem_support_iff.mp hb,show(0:ftJ).coeff s=0 from by simp]
           rw[RingHom.id_apply,Polynomial.coeff_smul,hterm (c•r),hterm r,
            Polynomial.coeff_smul,MvPolynomial.coeff_smul] }
       have hevS_coeff (r:Polynomial ftJ) (b:ℕ):(evS r).coeff b=(r.coeff b).coeff s:=by
        simp only[evS,LinearMap.coe_mk,AddHom.coe_mk,Polynomial.finsetSum_coeff,
         Polynomial.coeff_monomial,Finsupp.single_apply,Finset.sum_ite_eq']
        split_ifs with hb
        · rfl
        · rw[Polynomial.notMem_support_iff.mp hb,MvPolynomial.coeff_zero];rfl
       have hevS_mul (pL:Polynomial L) (r:Polynomial ftJ):
         evS (pL.map MvPolynomial.C*r)=pL*evS r:=by
        apply Polynomial.ext;intro b
        rw[hevS_coeff,Polynomial.coeff_mul,Polynomial.coeff_mul,MvPolynomial.coeff_sum]
        apply Finset.sum_congr rfl;rintro ⟨b1,b2⟩ _
        rw[Polynomial.coeff_map,MvPolynomial.coeff_C_mul,hevS_coeff]
       have hdiv:=Polynomial.modByMonic_add_div q H_pow
       have hev_div:=congrArg evS hdiv
       have hH_eq:H_pow=(D.block i^Lpole).map MvPolynomial.C:=by
        simp[H_pow,Polynomial.map_pow]
       have hmul_div:evS (H_pow*(q /ₘ H_pow))=D.block i^Lpole*evS (q /ₘ H_pow):=by
        rw[hH_eq,hevS_mul]
       rw[map_add,hmul_div] at hev_div
       have hq0:evS q=0:=by apply Polynomial.ext;intro b;rw[hevS_coeff,hq b,Polynomial.coeff_zero]
       rw[hq0] at hev_div
       have hdvd:D.block i^Lpole∣evS (q %ₘ H_pow):=
        ⟨-(evS (q /ₘ H_pow)),by linear_combination hev_div⟩
       have hdeg_lt:(evS (q %ₘ H_pow)).degree<(D.block i^Lpole).degree:=by
        by_cases hz:evS (q %ₘ H_pow)=0
        · rw[hz,Polynomial.degree_zero,
           Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero)]
          exact WithBot.bot_lt_coe _
        · rw[Polynomial.degree_eq_natDegree hz,
           Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero),
           Polynomial.natDegree_pow,D.degree i]
          have hlt':(evS (q %ₘ H_pow)).natDegree<h*Lpole:=by
           by_contra hge;push Not at hge
           have hlc:=Polynomial.leadingCoeff_ne_zero.mpr hz
           rw[Polynomial.leadingCoeff,hevS_coeff] at hlc
           have hltm:=Polynomial.degree_modByMonic_lt q hH_pow_monic
           by_cases hm0:q %ₘ H_pow=0
           · simp[hm0] at hlc
           · rw[Polynomial.degree_eq_natDegree hm0,
              Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero,hH_pow_deg] at hltm
             have hlt_nat:(q %ₘ H_pow).natDegree<h*Lpole:=by exact_mod_cast hltm
             rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),MvPolynomial.coeff_zero] at hlc
             exact hlc rfl
          have hcomm:h*Lpole=Lpole*h:=mul_comm _ _
          exact_mod_cast (by omega:(evS (q %ₘ H_pow)).natDegree<Lpole*h)
       have hrem0:evS (q %ₘ H_pow)=0:=Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
       simpa[hevS_coeff] using congrArg (fun r:Polynomial L=>r.coeff a) hrem0
      apply hzero_coeff
      intro b
      change ftM (kfa i m.1 P.1) e b s=0
      rw[kcn]
      split_ifs with hs0
      · apply hU P.2 e b (s+Finsupp.single (ke9 i) m.1)
        intro hc
        have hbd:=hrect_bounds _ hc.2
        have hsi:(s+Finsupp.single (ke9 i) m.1) i=s i:=by
         have hne:i≠ke9 i:=by fin_cases i<;>decide
         simp[Finsupp.single_eq_of_ne hne]
        rw[hsi] at hbd
        exact hnot ⟨hbd.1,hs0⟩
      · rfl
     exact⟨hP_e,ha,hs_ok.1,hs_ok.2⟩⟩
    map_add':=fun P Q=>by
     apply Subtype.ext
     change keK H_pow (kfa i m.1 (P.1+Q.1)) =
      keK H_pow (kfa i m.1 P.1)+keK H_pow (kfa i m.1 Q.1)
     rw[map_add,keL _ hH_pow_monic]
    map_smul':=fun c P=>by
     apply Subtype.ext
     change keK H_pow (kfa i m.1 (c•P.1)) =
      c•keK H_pow (kfa i m.1 P.1)
     rw[map_smul,keM _ hH_pow_monic] }
 let Φ:U →ₗ[L] (Fin (A_oth+1)→ Slice ⧸ KerSlice):=
  LinearMap.pi fun m=>KerSlice.mkQ.comp (sliceMap m)
 have hker_le:Module.finrank L (LinearMap.ker Φ) ≤
   Module.finrank L (U⊓kgL Crt i Lpole g:Submodule L dZ1):=by
  haveI:Module.Finite L (U⊓kgL Crt i Lpole g:Submodule L dZ1):=
   Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  let incl:LinearMap.ker Φ →ₗ[L]
    (U⊓kgL Crt i Lpole g:Submodule L dZ1):=
   { toFun:=fun x=>⟨x.1.1,x.1.2,fun m=>by
      by_cases hm:m≤A_oth
      · have hq0:=congrFun (LinearMap.mem_ker.mp x.2) ⟨m,by omega⟩
        have hmem:sliceMap ⟨m,by omega⟩ x.1∈KerSlice:=(Submodule.Quotient.mk_eq_zero _).mp hq0
        have hmod_pole:keK H_pow (kfa i m x.1.1)∈kgM Crt i Lpole g:=
         hmem.2
        intro r hr
        have hdiff_dvd:(MvPolynomial.C H_pow:dZ1) ∣
          (kfa i m x.1.1-keK H_pow (kfa i m x.1.1)):=by
         refine⟨∑e∈(kfa i m x.1.1).support,
          MvPolynomial.monomial e (((kfa i m x.1.1).coeff e) /ₘ H_pow), ?_⟩
         apply MvPolynomial.ext;intro e
         rw[MvPolynomial.coeff_sub,kcs H_pow hH_pow_monic,
          MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum]
         simp only[MvPolynomial.coeff_monomial,Finset.sum_ite_eq',MvPolynomial.mem_support_iff]
         split_ifs with he
         · have hdiv:=Polynomial.modByMonic_add_div ((kfa i m x.1.1).coeff e) H_pow
           linear_combination -hdiv
         · have hz:(kfa i m x.1.1).coeff e=0:=by simpa using he
           rw[hz,Polynomial.zero_modByMonic,sub_zero,mul_zero]
        have hdiff_hasse:(MvPolynomial.C H_pow:dZ1) ∣
          (kgc i r (kfa i m x.1.1) -
           kgc i r (keK H_pow (kfa i m x.1.1))):=by
         rw[←map_sub]
         obtain⟨Q0,hQ0⟩:=hdiff_dvd
         refine⟨kgc i r Q0, ?_⟩
         apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a
         rw[kgg,kgg,kcu,hQ0,
          MvPolynomial.coeff_C_mul,MvPolynomial.coeff_C_mul,
          show H_pow=(D.block i^Lpole).map MvPolynomial.C from by simp[H_pow,Polynomial.map_pow],
          Polynomial.coeff_mul,Polynomial.coeff_mul,map_sum]
         apply Finset.sum_congr rfl;rintro ⟨a1,a2⟩ _
         rw[Polynomial.coeff_map, ←MvPolynomial.smul_eq_C_mul, ←MvPolynomial.smul_eq_C_mul,
          map_smul,kcu]
        have hdiff_fwd:=map_dvd (fuv (D.block i) (fuC i Crt)).toRingHom hdiff_hasse
        have hC_H:fuv (D.block i) (fuC i Crt) (MvPolynomial.C H_pow) =
          MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^Lpole):=by
         change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C H_pow)=_
         rw[MvPolynomial.eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom]
         congr 1;simp only[H_pow,Polynomial.map_pow,Polynomial.map_map]
         congr 1
        change fuv (D.block i) (fuC i Crt) (MvPolynomial.C H_pow)∣ _ at hdiff_fwd
        rw[hC_H,map_sub] at hdiff_fwd
        have hsmall:(MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^(Lpole-2*r)):fuu) ∣
          MvPolynomial.C (((D.block i).map (algebraMap L SeedField))^Lpole):=
         map_dvd MvPolynomial.C (pow_dvd_pow _ (Nat.sub_le _ _))
        simpa[sub_add_cancel] using dvd_add (dvd_trans hsmall hdiff_fwd) (hmod_pole r hr)
      ·
       have hzero:kfa i m x.1.1=0:=by
        apply MvPolynomial.ext;intro e;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
        change ftM (kfa i m x.1.1) e a s=0
        rw[kcn]
        split_ifs with hs0
        · apply hU x.1.2 e a (s+Finsupp.single (ke9 i) m)
          intro hc
          have hbd:=(hrect_bounds _ hc.2).2
          simp[hs0] at hbd;omega
        · rfl
       rw[hzero];exact Submodule.zero_mem _⟩
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
  have hinj:Function.Injective incl:=fun x y hxy=>
   Subtype.ext (Subtype.ext (congrArg (fun z:(U⊓kgL Crt i Lpole g:Submodule L dZ1)=>(z:dZ1)) hxy))
  exact LinearMap.finrank_le_finrank_of_injective hinj
 haveI:Module.Finite L Slice:=(fuo L i A_act (h*Lpole) Dcap w t₀ u).1
 have hquot_le:Module.finrank L (Slice ⧸ KerSlice) ≤
   h*((A_act+1)*Lpole*fup Dcap w t₀ u -
    ((A_act+1)*kg0 Dcap w t₀ u Lpole g-kgP Dcap w t₀ u Lpole g)):=by
  have hadd:=Submodule.finrank_quotient_add_finrank KerSlice
  have hker_eq:Module.finrank L KerSlice =
    Module.finrank L (Slice⊓kgM Crt i Lpole g:Submodule L dZ1):=by
   let eqv:KerSlice ≃ₗ[L] (Slice⊓kgM Crt i Lpole g:Submodule L dZ1):=
    { toFun:=fun x=>⟨x.1.1,x.1.2,x.2.2⟩
      invFun:=fun x=>⟨⟨x.1,x.2.1⟩,x.2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
   exact eqv.finrank_eq
  have hcodim:Module.finrank L Slice ≤
    h*((A_act+1)*Lpole*fup Dcap w t₀ u -
     ((A_act+1)*kg0 Dcap w t₀ u Lpole g-kgP Dcap w t₀ u Lpole g)) +
    Module.finrank L (Slice⊓kgM Crt i Lpole g:Submodule L dZ1):=
   kgY hlo hhi D Crt i A_act Lpole Dcap w t₀ u g
  rw[hker_eq] at hadd
  omega
 haveI:Module.Finite L (Slice ⧸ KerSlice):=Module.Finite.of_surjective KerSlice.mkQ (Submodule.mkQ_surjective _)
 have htarget:Module.finrank L (Fin (A_oth+1)→ Slice ⧸ KerSlice) ≤
   (A_oth+1)*h*((A_act+1)*Lpole*fup Dcap w t₀ u -
    ((A_act+1)*kg0 Dcap w t₀ u Lpole g-kgP Dcap w t₀ u Lpole g)):=by
  rw[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
   mul_assoc]
  exact Nat.mul_le_mul_left (A_oth+1) hquot_le
 have hnull:=Φ.finrank_range_add_finrank_ker
 have hrange:=(LinearMap.range Φ).finrank_le.trans htarget
 omega
end
end dRo.dRq
end
end
end
namespace dRo.dRq
open Finset dRp.dRn dRo.dRr
variable{D w q k:ℕ}
/-- Columns not paid by the original zero-order rank bound. -/
def bcq(D w q k:ℕ):=(axa q w).filter fun i=>
 q+k+i.1<w+(D+w)∧w+(D+w)≤q+k+i.1+i.2
lemma kgX(t u:ℕ)(hq:q≤D):
  kgW w t u (D+w) q k≤kfE w (D+w) 0 q k+(bcq D w q k).card:=by
 unfold kgW
 generalize hs:Finset.filter (discard w (D+w) q k) _=s
 have hm (i:ℕ×ℕ) (hi:i∈s):
   i.2≤ i.1∧i.1≤q∧i.1+i.2≤w∧(k<w∨q+k+i.1<w+(D+w)):=by
  rw[←hs] at hi
  simp only[mem_filter,mem_product,mem_range,discard] at hi
  omega
 let P:=fun i:ℕ×ℕ=>q+k+i.1+i.2<w+(D+w)
 rw[←card_filter_add_card_filter_not (s:=s) P]
 apply Nat.add_le_add
 · unfold kfE
   refine Finset.card_le_card_of_injOn (fun i=>(i.1-i.2,i.2)) ?_ ?_
   · intro i hi
     simp only[SetLike.mem_coe,mem_filter,P] at hi
     have:=hm i hi.1
     simp only[SetLike.mem_coe,mem_filter,mem_product,mem_range]
     omega
   · intro i hi j hj h
     simp only[SetLike.mem_coe,mem_filter] at hi hj
     have:=hm i hi.1
     have:=hm j hj.1
     simp only[Prod.mk.injEq] at h
     ext<;>omega
 · apply card_le_card
   intro i hi
   simp only[mem_filter,P] at hi
   have:=hm i hi.1
   simp only[bcq,mem_filter,kd7]
   omega
def d0k(D w:ℕ):ℕ:= ∑q∈range (D+1), ∑i∈axa q w,i.2
lemma kds(D w q:ℕ):
  ∑k∈range (w+(D+w)),(bcq D w q k).card≤ ∑i∈axa q w,i.2:=by
 simp only[bcq,card_eq_sum_ones,sum_filter]
 rw[sum_comm]
 refine sum_le_sum fun i hi=> ?_
 rw[←sum_filter,←card_eq_sum_ones,←card_range i.2]
 refine card_le_card_of_injOn (fun k=>w+(D+w)-1-(q+k+i.1)) ?_ ?_
 · intro k hk
   simp only[SetLike.mem_coe,mem_filter,mem_range,card_range] at hk ⊢
   omega
 · intro k hk j hj e
   simp only[SetLike.mem_coe,mem_filter,mem_range,card_range] at hk hj e
   omega
lemma kgU(hw:w≤D):
  (d0k D w:ℤ)=(fur D w w (w/2):ℤ) -
   2*(fuq D w w (w/2):ℤ)+D*(fup D w w (w/2):ℤ):=by
 have he:(fur D w w (w/2):ℤ) =
   (∑a∈range (w+1),(atoms D w a:ℤ)*a)+(d0k D w:ℤ):=by
  unfold d0k fur
  simp only[←kd5,Nat.cast_sum,depth,Nat.cast_add,sum_add_distrib]
  rw[j9O (f:=fun _ i=>(i.1:ℤ))]
  simp[atoms,sum_const,Nat.card_Ico,mul_assoc]
 rw[he,kgC hw,kgB,Nat.cast_sum,Finset.mul_sum]
 simp only[mul_add,sum_add_distrib,mul_comm (D:ℤ)]
 ring
lemma kgT(c:ℕ→ℕ)(m q z y:ℕ)(h:q+m≤D+1)(hzy:z≤y):
  kdF c m q y≤kdF c m q z+D*(y-z):=by
 induction m generalizing q z y with
 | zero=>simp[kdF]
 | succ m ih=>
  simp only[kdF]
  have ht:=ih (q+1) (z-min z (c q)) (y-min y (c q)) (by omega) (by omega)
  have hh:=Nat.mul_le_mul_right (min y (c q)-min z (c q)) (show q≤D by omega)
  have hr:y-z=min y (c q)-min z (c q)+((y-min y (c q))-(z-min z (c q))):=by omega
  rw[hr,Nat.mul_add]
  rw[Nat.mul_sub,Nat.mul_sub] at hh
  have hz:=Nat.mul_le_mul_left q (show min z (c q)≤ min y (c q) by omega)
  have hx:=Nat.mul_le_mul_left D (show min z (c q)≤ min y (c q) by omega)
  rw[Nat.mul_sub D (min y (c q))]
  omega
theorem kg2(D w:ℕ)(t₀:ℕ)(u g:ℕ):
  fuh D w t₀ u (D+w) 0≤kg0 D w t₀ u (D+w) g+d0k D w ∧
  kgP D w t₀ u (D+w) g≤fug D w t₀ u (D+w) 0+D*d0k D w:=by
 let δ:=fun k=> ∑q∈range (D+1),(bcq D w q k).card
 have hs: ∑k∈range (w+(D+w)),δ k≤d0k D w:=by
  unfold δ d0k
  rw[sum_comm]
  exact sum_le_sum fun q _=>kds D w q
 have hu (k:ℕ):kdD D w t₀ u (D+w) 0 k≤kgS D w t₀ u (D+w) g k+δ k:=by
  unfold kdD kgS δ
  rw[←sum_add_distrib]
  refine sum_le_sum fun q hq=> ?_
  have:=kgX (w:=w) (k:=k) t₀ u (Nat.le_of_lt_succ (mem_range.mp hq))
  unfold kci kgO khe
  omega
 constructor
 · refine le_trans ?_ (Nat.add_le_add_left hs _)
   unfold fuh kg0
   rw[←sum_add_distrib]
   exact sum_le_sum fun k _=>hu k
 · refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left D hs) _)
   unfold kgP fug
   rw[Finset.mul_sum,←sum_add_distrib]
   refine sum_le_sum fun k _=> ?_
   have hz:kgS D w t₀ u (D+w) g k≤kdD D w t₀ u (D+w) 0 k:=
    sum_le_sum fun q _=>min_le_left _ _
   have hn:kgR D w t₀ u (D+w) g k≤kdC D w t₀ u (D+w) 0 k:=
    sum_le_sum fun q _=>Nat.mul_le_mul_left q (min_le_left _ _)
   have hf:=kgT (D:=D) (fun q=>kca w t₀ u (D+w) q k)
    (D+1) 0 _ _ (by omega) hz
   have hd:=Nat.mul_le_mul_left D (Nat.sub_le_iff_le_add'.mpr (hu k))
   unfold kgQ kdB kdE
   omega
end dRo.dRq
namespace baw.dZS.dZT
set_option maxSynthPendingDepth 16
noncomputable section
open K1 (I)
open a6C (L)
open dZW (dZ0 dZR)
open dZX.dZY (dZ1 ft7 ftM)
open dRo.dRr dRo.dRq
open baw.avW (balance avw)
open scoped Classical
def d0j{h:ℕ}{Dpole:dZ0 h}(Crt:dZR Dpole)
  (word:I→ L)(S D w g f:ℕ):=
 ft7 word S⊓kgL Crt 0 (D+w) g ⊓
  ful Crt 1 (D+w) f
def kgK(h S T k D w:ℕ)(t₀:ℕ)(u g f A B:ℕ):ℤ:=
 ((A+1:ℤ)*(B+1:ℤ) *
    (((S:ℤ)*T)*fup D w t₀ u-(k:ℤ)*fuq D w t₀ u +
    fur D w t₀ u-(Fintype.card K1.I:ℤ)*ftx S D w t₀ u) +
   (B+1:ℤ)*(h:ℤ)*((A+1:ℤ)*kg0 D w t₀ u (D+w) g-kgP D w t₀ u (D+w) g) +
   (A+1:ℤ)*(h:ℤ)*((B+1:ℤ)*fuh D w t₀ u (D+w) f-fug D w t₀ u (D+w) f))
theorem d0i(h S T k D w:ℕ)(t₀:ℕ)(u g A B:ℕ):
  balance h S T k D w t₀ u 0 0 A B -
   ((B:ℤ)+1)*h*((A:ℤ)+1+D)*(d0k D w:ℤ)≤kgK h S T k D w t₀ u g 0 A B:=by
 obtain⟨h₁,h₂⟩:=kg2 D w t₀ u g
 have h₃:=Int.ofNat_le.mpr h₁
 have h₄:=Int.ofNat_le.mpr h₂
 push_cast at h₃ h₄
 unfold kgK balance
 have hp:=mul_le_mul_of_nonneg_left h₃ (show(0:ℤ)≤((B:ℤ)+1)*h*((A:ℤ)+1) by positivity)
 have hq:=mul_le_mul_of_nonneg_left h₄ (show(0:ℤ)≤((B:ℤ)+1)*h by positivity)
 linear_combination hp+hq
theorem d0a
  {h:ℕ}(hlo:0<h)(hhi:h<K1.p)(Dpole:dZ0 h)(Crt:dZR Dpole)
  (word:I→ L)(S T k D w g f A B P:ℕ)
  (hw:2*P≤w)(hd:w+2*P≤D)(hs:2*S+8*P≤w+2*D)
  (hW:D*(k-2*h)≤S*T+w)(hk:2*h≤k):
  36*kgK h S T k D w w (w/2) g f A B +
   ((A:ℤ)+1)*(B+1)*fui S D w P (k-2*h) (S*T) 0 ≤
   36*(Module.finrank L ↥(fub D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓
     d0j Crt word S D w g f):ℤ):=by
 let t:=w
 let u:=w/2
 let Amb:=fub D w t u A B k (S*T+2*h*(D+w))
 have⟨hfin_Amb,hdim_Amb⟩:=fus D w t u A B k (S*T+2*h*(D+w))
 have:Module.Finite L Amb:=hfin_Amb
 let U1:Submodule L dZ1:=Amb
 have hU1_le:U1≤ftK D w t u A B:=
  fut D w t u A B k (S*T+2*h*(D+w))
 have hcodim2:=kgN hlo hhi Dpole Crt 0 (D+w) D w t u g A B hU1_le
 simp only[↓reduceIte] at hcodim2
 let U2:Submodule L dZ1:=U1⊓kgL Crt 0 (D+w) g
 have:Module.Finite L U2:=Module.Finite.of_injective (Submodule.inclusion inf_le_left)
  (Submodule.inclusion_injective inf_le_left)
 have hU2_le:U2≤ftK D w t u A B:=inf_le_left.trans hU1_le
 have hcodim3:=fum hlo hhi Dpole Crt 1 (D+w) D w t u f A B hU2_le
 simp only[Fin.one_eq_zero_iff,Nat.reduceEqDiff, ↓reduceIte] at hcodim3
 let U3:Submodule L dZ1:=U2⊓ful Crt 1 (D+w) f
 have hthin (A g:ℕ):(((A+1)*(D+w)*fup D w t u -
   ((A+1)*kg0 D w t u (D+w) g-kgP D w t u (D+w) g):ℕ):ℤ) ≤
    ((A+1:ℤ)*(D+w)*fup D w t u -
     ((A+1:ℤ)*kg0 D w t u (D+w) g-kgP D w t u (D+w) g)):=by
  set P0:=(A+1)*kg0 D w t u (D+w) g
  set G0:=kgP D w t u (D+w) g
  set M0:=(A+1)*(D+w)*fup D w t u
  have hbd:P0-G0≤M0:=by
   have h1:=kg5 L 0 A (D+w) D w t u g 0 1 0 one_ne_zero
   have⟨hfin_s,hdim_s⟩:=fuo L 0 A (D+w) D w t u
   have:=hfin_s
   exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  change ((M0-(P0-G0):ℕ):ℤ)≤_
  have hP0:(P0:ℤ)=(A+1:ℤ)*kg0 D w t u (D+w) g:=by simp[P0]
  have hM0:(M0:ℤ)=(A+1:ℤ)*(D+w)*fup D w t u:=by simp[M0]
  rw[←hP0, ←hM0];omega
 have hsub (A g:ℕ):(((A+1)*(D+w)*fup D w t u-((A+1)*fuh D w t u (D+w) g-fug D w t u (D+w) g):ℕ):ℤ) ≤
    ((A+1:ℤ)*(D+w)*fup D w t u -
     ((A+1:ℤ)*fuh D w t u (D+w) g-fug D w t u (D+w) g)):=by
  set P0:=(A+1)*fuh D w t u (D+w) g
  set G0:=fug D w t u (D+w) g
  set M0:=(A+1)*(D+w)*fup D w t u
  have hbd:P0-G0≤M0:=by
   have h1:=fuk L 0 A (D+w) D w t u g 0 1 0 one_ne_zero
   have⟨hfin_s,hdim_s⟩:=fuo L 0 A (D+w) D w t u
   have:=hfin_s
   exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
  change ((M0-(P0-G0):ℕ):ℤ)≤_
  have hP0:(P0:ℤ)=(A+1:ℤ)*fuh D w t u (D+w) g:=by simp[P0]
  have hM0:(M0:ℤ)=(A+1:ℤ)*(D+w)*fup D w t u:=by simp[M0]
  rw[←hP0, ←hM0];omega
 have hc2:(Module.finrank L U1:ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*fup D w t u -
    ((A+1)*kg0 D w t u (D+w) g-kgP D w t u (D+w) g):ℕ):ℤ) +
   (Module.finrank L U2:ℤ):=by
  exact_mod_cast hcodim2
 have hc3:(Module.finrank L U2:ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*fup D w t u -
    ((B+1)*fuh D w t u (D+w) f-fug D w t u (D+w) f):ℕ):ℤ) +
   (Module.finrank L U3:ℤ):=by
  exact_mod_cast hcodim3
 have h2:((B+1:ℤ)*(h:ℤ))*(((A+1)*(D+w)*fup D w t u -
    ((A+1)*kg0 D w t u (D+w) g-kgP D w t u (D+w) g):ℕ):ℤ) ≤
   ((B+1:ℤ)*(h:ℤ))*((A+1:ℤ)*(D+w)*fup D w t u -
    ((A+1:ℤ)*kg0 D w t u (D+w) g-kgP D w t u (D+w) g)):=
  mul_le_mul_of_nonneg_left (hthin A g) (by positivity)
 have h3:((A+1:ℤ)*(h:ℤ))*(((B+1)*(D+w)*fup D w t u -
    ((B+1)*fuh D w t u (D+w) f-fug D w t u (D+w) f):ℕ):ℤ) ≤
   ((A+1:ℤ)*(h:ℤ))*((B+1:ℤ)*(D+w)*fup D w t u -
    ((B+1:ℤ)*fuh D w t u (D+w) f-fug D w t u (D+w) f)):=
  mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
 have hdim_Amb':((A+1:ℤ)*(B+1:ℤ)) *
   (((S:ℤ)*T+2*(h:ℤ)*(D+w))*fup D w t u -
    (k:ℤ)*fuq D w t u+fur D w t u)≤(Module.finrank L Amb:ℤ):=by
  push_cast at hdim_Amb
  exact hdim_Amb
 have hU3:U3≤Amb:=inf_le_left.trans inf_le_left
 have:Module.Finite L U3:=Module.Finite.of_injective (Submodule.inclusion hU3)
  (Submodule.inclusion_injective hU3)
 have heAmb:U3≤fub D w w (w/2) A B ((k-2*h)+2*h) (S*T+2*h*(D+w)):=by
  rw[Nat.sub_add_cancel hk]
  exact hU3
 have hcod:=aHV S D w P (k-2*h) (S*T) (2*h) A B word hw hd hs hW U3 heAmb
  (by
   intro F hF
   apply fQb Crt D w 0 f A B k (S*T+2*h*(D+w)) F
   refine⟨⟨hF.1.1,?_⟩,hF.2⟩
   intro j r hr
   have hzero:r=0:=Nat.eq_zero_of_le_zero hr
   subst r
   exact hF.1.2 j 0 (Nat.zero_le _))
 have heq:
   (fub D w w (w/2) A B k (S*T+2*h*(D+w))⊓d0j Crt word S D w g f) =
    U3⊓ft7 word S:=by
  ext F
  constructor
  · intro hp
    exact⟨⟨⟨hp.1,hp.2.1.2⟩,hp.2.2⟩,hp.2.1.1⟩
  · intro hp
    exact⟨hp.1.1.1,⟨⟨hp.2,hp.1.1.2⟩,hp.1.2⟩⟩
 rw[heq]
 unfold kgK
 dsimp only[U1,t,u] at hc2 hc3 h2 h3 hdim_Amb'
 linarith only[hcod,hc2,hc3,h2,h3,hdim_Amb']
end
end baw.dZS.dZT
noncomputable section
namespace baw.avW.Mixed
open dRo.dRq
open dZX.dZY (dZ1)
open dRo.kbB (kbK kgi)
open dRo.dTh (dVZ)
open K1 (I K p)
open a6C (L)
open dZW (dZ0 dZR)
open Module Finset
variable{h i j:ℕ}{U:Submodule L dZ1}
variable{D₀ W₀ H₀ A₀ B₀:ℕ}
def axa(D₀ W₀ H₀ A₀ B₀:ℕ)(U:Submodule L dZ1)(h i:ℕ):Submodule L dZ1:=
 fub D₀ W₀ W₀ (W₀/2) A₀ B₀ (131071+h) (H₀-i)⊓U
instance kdh (D₀ W₀ H₀ A₀ B₀:ℕ) (U:Submodule L dZ1) (h i:ℕ):Module.Finite L (axa D₀ W₀ H₀ A₀ B₀ U h i):=by
 unfold axa
 have hf:Module.Finite L (fub D₀ W₀ W₀ (W₀/2) A₀
  B₀ (131071+h) (H₀-i)):=(fus D₀ W₀ W₀ (W₀/2) A₀
  B₀ (131071+h) (H₀-i)).1
 exact Submodule.finiteDimensional_of_le (K:=L) (V:=dZ1)
  (S₂:=fub D₀ W₀ W₀ (W₀/2) A₀ B₀ (131071+h) (H₀-i)) inf_le_left
theorem kd6(hij:i≤j):axa D₀ W₀ H₀ A₀ B₀ U h j≤axa D₀ W₀ H₀ A₀ B₀ U h i:=by
 exact inf_le_inf_right _ (kcX (Nat.sub_le_sub_left hij _))
theorem acv(U:Submodule L dZ1)(h:ℕ):axa D₀ W₀ H₀ A₀ B₀ U h (H₀)= ⊥ := by
 apply le_bot_iff.mp
 intro P hp
 apply(Submodule.mem_bot _).mpr
 have ht:=hp.1
 rw[Nat.sub_self] at ht
 exact kc2 (by omega) ht
def drop(D₀ W₀ H₀ A₀ B₀:ℕ)(U:Submodule L dZ1)(h i:ℕ):=
 finrank L (axa D₀ W₀ H₀ A₀ B₀ U h i)-finrank L (axa D₀ W₀ H₀ A₀ B₀ U h (i+1))
theorem dNL(U:Submodule L dZ1)(h n:ℕ):
  (∑i∈range n,drop D₀ W₀ H₀ A₀ B₀ U h i)+finrank L (axa D₀ W₀ H₀ A₀ B₀ U h n)=finrank L (axa D₀ W₀ H₀ A₀ B₀ U h 0):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
  exact Submodule.finrank_mono (kd6 (Nat.le_succ _))
theorem kdt(U:Submodule L dZ1)(h:ℕ):
  ∑i∈range (H₀),drop D₀ W₀ H₀ A₀ B₀ U h i=finrank L (axa D₀ W₀ H₀ A₀ B₀ U h 0):=by
 have hx:=dNL (D₀:=D₀) (W₀:=W₀) (H₀:=H₀) (A₀:=A₀) (B₀:=B₀) U h (H₀)
 rw[acv,finrank_bot,add_zero] at hx
 exact hx
theorem kch(hi:i<H₀):
  ∃f:Fin (drop D₀ W₀ H₀ A₀ B₀ U h i)→dZ1,(∀a,f a∈axa D₀ W₀ H₀ A₀ B₀ U h i) ∧
   LinearIndependent dVZ (fun a (j l:ℕ)=>slice (f a) j l):=by
 let W:=H₀-(i+1)
 let T:=Amb D₀ W₀ A₀ B₀ (131071+h)
 have le:axa D₀ W₀ H₀ A₀ B₀ U h i≤T (W+1):=by
  rw[show W+1=H₀-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=kgr (E:=L) (M:=dZ1) (axa D₀ W₀ H₀ A₀ B₀ U h i) (T W)
 have li:=kdq (fun a=>le (hf a)) ht
 have eq:axa D₀ W₀ H₀ A₀ B₀ U h i⊓T W=axa D₀ W₀ H₀ A₀ B₀ U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (kd6 (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop D₀ W₀ H₀ A₀ B₀ U h i=n by unfold drop;omega]
 exact⟨f,hf,li⟩
open MvPolynomial (mem_restrictSupport_iff)
open ahk.Geo (slots)
open dRo.kbB (kgj)
variable{P:dZ1}
theorem kc3(hp:P∈axa D₀ W₀ H₀ A₀ B₀ U h i):
  entry P∈ba8 slots dVZ D₀ W₀ ![A₀,B₀]:=by
 have hh:=kgj (fut _ _ _ _ _ _ _ _ hp.1)
 simp only[bd8.dTf.kcc,min_eq_left (show W₀≤W₀+W₀/2 by omega)] at hh
 apply(mem_restrictSupport_iff _).mpr
 intro r hr
 obtain⟨hd,_,hw,ha,hb⟩:=kb9 (d:=D₀) (w:=W₀) (t:=W₀)
  (u:=W₀/2) (a:=A₀) (b:=B₀) hh hr
 refine⟨hd,hw,?_⟩
 intro j;fin_cases j
 · exact ha
 · exact hb
end baw.avW.Mixed
end
noncomputable section
namespace baw.Lift
open abk.Protocol abk.a5m abk.a5m.Orbit
open dZW (dZ0 dZR d0b kbG)
open scoped Classical in
def dQC(g:a5j)(w:K)(t:Finset K)(h τ C:ℕ):Prop:=
 6≤C∧C≤τ ∧
  ∃nh≤h,h≤2*nh∧6≤2*nh∧(∀z∈t,(g z).natDegree≤131071+(2*nh-h)) ∧
  ∃D:dZ0 nh,Nonempty (dZR D)∧(∀j i,(D.block j).eval (d0b i)≠0) ∧
   (∀z∈t,kbG D (z-w) (g z)) ∧
   ∃b,178276+2*b+2≤131071+(2*nh-h)+τ ∧
    b≤nh∧(∀i,kbQ (D.block i) C nh) ∧
    ∀i,(D.block i).natDegree≤b+(D.block i).roots.toFinset.card
end baw.Lift
end
noncomputable section
namespace baw.avW.Mixed
section
open baw.avW
open baw.Lift
open dZX.dZY (dZ1)
open a6C (L a7X)
open dZW (dZ0 dZR d0b)
open dZV (dZZ)
open dRp.adI (specialize mixed)
open Module Finset
open abk.Protocol abk.a5m abk.a5m.Orbit
variable{r:I→K}{g F:a5j}{t:Finset K}{B V:Polynomial K}
variable{a h τ C:ℕ}{w:K}{U:Submodule L dZ1}
variable{A₀ B₀:ℕ}
structure dZU(D₀ W₀ H₀ A₀ B₀:ℕ) (g:a5j) (w:K) (t:Finset K) (h τ C₀ C₁:ℕ)
  (aas:ℤ)(U:Submodule L dZ1):Prop where
 lo:6≤C₀
 le:C₀≤C₁
 cap:C₁≤τ
 hi:H₀≤6*K1.p
 rank:aas≤36*(finrank L (axa D₀ W₀ H₀ A₀ B₀ U h 0):ℤ)
 adO:∀i<H₀, ∀P∈axa D₀ W₀ H₀ A₀ B₀ U h i, ∀z∈t,
  ∀a b m:ℕ,τ*m+C₀*a+C₁*b≤ i →
   dZZ (specialize (mixed a b P) (z-w)) (a7X (g z)) (m+1)
open baw.dZS baw.dZS.dZT dRo.dRq
def altitude(S D w h:ℕ):=S*178276+2*h*(D+w)
/-- The bound is scaled by 36 to avoid taking a floor on the diagonal refund. -/
def aaP(S D w P A B h:ℕ):ℤ:=
 36*(balance h S 178276 (131071+h) D w w (w/2) 0 0 A B -
    ((B:ℤ)+1)*h*((A:ℤ)+1+D)*(d0k D w:ℤ)) +
   ((A:ℤ)+1)*(B+1)*fui S D w P (131071+h-2*h) (S*178276) 0
structure ajh(S D w P h:ℕ):Prop where
 low:6≤2*h
 high:altitude S D w h≤6*K1.p
 width:2*P≤w
 dZ6:w+2*P≤D
 size:2*S+8*P≤w+2*D
 start:D*(131071+h-2*h)≤S*178276+w
 stop:2*h≤131071+h
/-- Lowering the pole degree by one and the degree bound by two preserves
    the main rank term. Only the nonnegative Plücker loss decreases. -/
theorem dZ4{h nh:ℕ}(hd:nh≤h)(hh:h≤2*nh)
  (S T D w A B:ℕ):
  balance h S T (131071+h) D w w (w/2) 0 0 A B ≤
  balance nh S T (131071+(2*nh-h)) D w w (w/2) 0 0 A B:=by
 unfold balance
 rw[dRp.dRn.units]
 push_cast [Nat.cast_sub hh]
 have H:=mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hd)
  (show 0≤((A:ℤ)+B+2)*fug D w w (w/2) (D+w) 0 by positivity)
 linarith only[H]
theorem dZ3{h nh:ℕ}(S D w:ℕ)(hd:nh≤h):
  altitude S D w nh≤altitude S D w h:=by
 unfold altitude
 gcongr
theorem ke0(A₀ B₀:ℕ)(c:Chord r g t B V F a w)
  (agree:∀z∈t,178276≤(marks r (g z)).card)
  (he:(a+891≤B.natDegree∧1145≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)(hlift:dQC g w t h τ C)
  {S D W P:ℕ}(fit:ajh S D W P h)(hsplitC:2*h≤C):
  ∃nh U,dZU D W (altitude S D W nh) A₀ B₀ g w t (2*nh-h) τ (2*h) C (aaP S D W P A₀ B₀ h) U:=by
 obtain⟨_,hcap,nh,hd,hh,hlower,hdegAll,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hqsmall,hsplit,hroots⟩:=hlift
 have hshift:131071+(2*nh-h)-2*nh=131071+h-2*h:=by omega
 obtain⟨m₀⟩:=(hsplit 0).agt
 obtain⟨m₁⟩:=(hsplit 1).agt
 let word:I→ L:=fun i=>algebraMap K L (r i)
 have low:=fit.low
 have hi:=(dZ3 S D W hd).trans fit.high
 refine⟨nh,d0j Crt word S D W (altitude S D W nh) 0,low,hsplitC,hcap,hi,?_,?_⟩
 · have hk:=fit.stop
   have hp:nh<K1.p:=by change nh<2130706433;omega
   have hr:=d0a (by omega:0<nh) hp Dpole Crt word S 178276 (131071+(2*nh-h))
    D W (altitude S D W nh) 0 A₀ B₀ P fit.width fit.dZ6 fit.size
     (by rw[hshift];exact fit.start) (by omega)
   have hearn:=d0i nh S 178276 (131071+(2*nh-h)) D W W (W/2)
    (altitude S D W nh) A₀ B₀
   have hbalance:=dZ4 hd hh S 178276 D W A₀ B₀
   have ad3:((B₀:ℤ)+1)*nh*((A₀:ℤ)+1+D)*(d0k D W:ℤ) ≤
     ((B₀:ℤ)+1)*h*((A₀:ℤ)+1+D)*(d0k D W:ℤ):=by
    gcongr
   rw[hshift] at hr
   refine le_trans ?_ hr
   unfold aaP
   exact add_le_add (mul_le_mul_of_nonneg_left ((sub_le_sub hbalance ad3).trans hearn)
    (by decide:(0:ℤ)≤36)) le_rfl
 intro i ih P hP z hz u v m hm
 have hdeg:(a7X (g z)).natDegree≤131071+(2*nh-h):=by
  rw[a7X,Polynomial.natDegree_map]
  exact hdegAll z hz
 have hit:∀j∈marks r (g z),(a7X (g z)).eval (d0b j)=word j:=by
  intro j hj
  have hj':=(Finset.mem_filter.mp hj).2
  dsimp only[a7X,d0b,word]
  rw[Polynomial.eval_map_apply,hj']
 obtain⟨ha,⟨hp,h₀⟩,h₁⟩:=hP
 have hhfit:=fit.stop
 exact d0e m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
  hit (hres z hz) hnode h₀ h₁ hsize (by change nh<2130706433;omega)
  (by change 178276+2*q+2<2130706433;omega) hroots ih.le hlower (by omega) hcap (ih.trans_le hi)
  (Nat.sub_add_cancel ih.le).le
  ((Nat.add_le_add_right (Nat.add_le_add_left
   (Nat.mul_le_mul_right u (Nat.mul_le_mul_left 2 hd)) _) _).trans hm)
end
section
open baw.avW dRo.dRq
open dZX.dZY (dZ1)
open dRo.dTh (dVZ bb9)
open K1 (I K p)
open a6C (L a7X)
open abk.a5m abk.a5m.Orbit
open Module Finset
open dRo.dRr (fup)
open scoped Classical
variable{D₀ W₀ H₀ h i j A B C C₀ C₁ τ:ℕ}{U:Submodule L dZ1}{R:ℤ}
variable{g:a5j}{t:Finset K}{w z:K}
open baw.baA
open baw.baA abk.Geometry MvPolynomial
open dRp.adI (specialize mixed kfZ src)
open dRo.dTh (dVZ bb9)
open dZX.dZY (dZ1)
open dZV (dZZ)
open a6C (L a7X)
open K1 (K)
open ahk.Geo (kfg slots point Ω)
open abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:dZ1}{a b m:ℕ}{d:Fin 5 →₀ ℕ}
def khz(τ C₀ C₁:ℕ):Fin 5→ℕ:= ![τ,τ,τ,C₀,C₁]
theorem khA(τ C₀ C₁:ℕ)(d:Fin 5 →₀ ℕ):
  Finsupp.weight (khz τ C₀ C₁) d=τ*f2r d+C₀*d 3+C₁*d 4:=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_five,khz,f2r]
 ring
theorem dZU.kgG(s:dZU D₀ W₀ H₀ A B g w t h τ C₀ C₁ R U)(hi:i<H₀)
  (hp:P∈axa D₀ W₀ H₀ A B U h i)(hz:z∈t)(ht:tailSize d=m)
  (hm:τ*f2r d+C₀*(d 3+a)+C₁*(d 4+b)≤ i)
  (hd:d∈(around (kfg g w z) (entry (mixed a b P))).support):False:=by
 have hx:i<6*bb9:=hi.trans_le s.hi
 have hh:6≤C₀:=s.lo
 have hh':6≤C₁:=hh.trans s.le
 induction m generalizing a b d with
 | zero=>
  have hm':f2r d<bb9:=by
   have h₀:=Nat.mul_le_mul_right (f2r d) (hh'.trans s.cap)
   omega
  have ht':=ht
  unfold tailSize at ht'
  exact kdY ht rfl hm' (s.adO i hi P hp z hz a b _
   (by simpa only[show d 3=0 by omega,show d 4=0 by omega,zero_add] using hm)) hd
 | succ m ih=>
  have hc:m+1<bb9:=by
   have h₀:=Nat.mul_le_mul_right (d 3+a) hh
   have h₁:=Nat.mul_le_mul_right (d 4+b) hh'
   unfold tailSize at ht
   omega
  unfold tailSize at ht
  by_cases hz₃:0<d 3
  · have hd':=kfJ hd hz₃ (by omega)
    rw[khB] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[f2r] at hm ⊢
      rw[show d 3-1+(a+1)=d 3+a by omega]
      exact hm
  · have hd':=kfJ hd (by omega:0<d 4) (by omega)
    rw[khk] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[f2r] at hm ⊢
      rw[show d 4-1+(b+1)=d 4+b by omega]
      exact hm
theorem dZU.kea(s:dZU D₀ W₀ H₀ A B g w t h τ C₀ C₁ R U)(hi:i<H₀)
  (hp:P∈axa D₀ W₀ H₀ A B U h i)(hz:z∈t):
  dZ2 (khz τ C₀ C₁) (kfg g w z) (entry P) (i+1):=by
 intro d hd
 rw[khA]
 by_contra! hc
 exact s.kgG (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end
end baw.avW.Mixed
end
noncomputable section
namespace baw.baA
open Finset MvPolynomial abk.Geometry
open scoped Classical
variable{σ ι K L:Type} [Field K][Field L]
local notation "R" => MvPolynomial σ K
variable{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
variable{I J:Ideal (MvPolynomial σ K)}
variable(D₀ W₀:ℕ)(e:(Fin 3 ⊕ ι) ≃ σ)(A:ι→ℕ)(Γ:Set (σ→K))
def keu(w:σ→ℕ)(t:ℕ):Submodule K R where
 carrier:={f | f∈ba8 e K D₀ W₀ A∧ ∀x∈Γ,dZ2 w x f t}
 zero_mem':=⟨Submodule.zero_mem _,fun _ _=>dZ2.zero _ _ _⟩
 add_mem' hf hg:=⟨Submodule.add_mem _ hf.1 hg.1,fun x hx=>(hf.2 x hx).add (hg.2 x hx)⟩
 smul_mem' c _ hf:=⟨Submodule.smul_mem _ c hf.1,fun x hx=>(hf.2 x hx).smul c⟩
theorem kev(w:σ→ℕ)(t:ℕ):
  keu D₀ W₀ e A Γ w t≤ba8 e K D₀ W₀ A:=fun _ hf=>hf.1
instance kdi [Fintype σ] [Fintype ι] (w:σ→ℕ) (t:ℕ):
  Module.Finite K (keu D₀ W₀ e A Γ w t):=by
 have:=(fyC e K D₀ W₀ A).2
 exact Submodule.finiteDimensional_of_le (kev D₀ W₀ e A Γ w t)
theorem kew[Fintype σ][Fintype ι][Algebra L K](ord:MonomialOrder σ)
  (n:ℕ)(p:Fin n→MvPolynomial σ L)
  (li:LinearIndependent L p)(hb:∀j,p j∈ba8 e L D₀ W₀ A)
  (ho:∀j x,x∈Γ→ ∃y:σ→ L,algebraMap L K ∘ y=x∧dZ2 w y (p j) t):
  n≤Module.finrank K (keu D₀ W₀ e A Γ w t):=by
 let V:=Submodule.span L (Set.range p)
 have hn:n=Module.finrank L V:=by
  simpa[V] using (finrank_span_eq_card li).symm
 rw[hn]
 have:Module.Finite L V:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 apply kd4 K ord
 have h:V≤((keu D₀ W₀ e A Γ w t).restrictScalars L).comap
   (MvPolynomial.mapAlgHom (Algebra.ofId L K)).toLinearMap:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change MvPolynomial.map (algebraMap L K) (p j)∈keu D₀ W₀ e A Γ w t
  refine⟨(mem_restrictSupport_iff _).mpr
   (Set.Subset.trans (support_map_subset _ _) ((mem_restrictSupport_iff _).mp (hb j))),?_⟩
  intro x hx
  obtain⟨y,rfl,hy⟩:=ho j x hx
  exact hy.map _
 exact fun f hf=>h hf
end baw.baA
end
noncomputable section
namespace baw.avW.Mixed
open baw.baA ahk.Geo ahk.Geo.ahm ahk.Geo.ahm.ahl
open dRp.dRn dRo.dRq
open dZX.dZY (dZ1)
open K1 (I K p)
open a6C (L)
open abk.a5m abk.a5m.Orbit
open abk.Geometry MvPolynomial Module Finset
open scoped Classical
variable{A B h i D₀ W₀ H₀ τ C₀ C₁:ℕ}{U:Submodule L dZ1}{R₀:ℤ}
variable{g:a5j}{w:K}{t:Finset K}
def aLv(g:a5j)(w:K)(t:Finset K)(A B D₀ W₀ τ C₀ C₁ i:ℕ):System:=
 keu D₀ W₀ slots ![A-1,B-1] (f2w g w t) (dZ9 τ C₀ C₁) (i+1)
theorem dZU.grade(s:dZU D₀ W₀ H₀ (A-1) (B-1) g w t h τ C₀ C₁ R₀ U)(hi:i<H₀):
  drop D₀ W₀ H₀ (A-1) (B-1) U h i≤finrank Ω (aLv g w t A B D₀ W₀ τ C₀ C₁ i):=by
 obtain⟨p,hp,li⟩:=kch (D₀:=D₀) (W₀:=W₀) (A₀:=A-1) (B₀:=B-1) (U:=U) (h:=h) hi
 refine kew D₀ W₀ slots ![A-1,B-1] (f2w g w t) MonomialOrder.lex _ (entry ∘ p)
  (kc4 li) (fun j=>kc3 (hp j)) ?_
 rintro j _ ⟨z,hz,rfl⟩
 exact⟨kfg g w z,rfl,s.kea hi (hp j) hz⟩
theorem dZU.dRb(s:dZU D₀ W₀ H₀ (A-1) (B-1) g w t h τ C₀ C₁ R₀ U):
  (R₀:ℚ)≤36 * ∑n∈range H₀,(finrank Ω (aLv g w t A B D₀ W₀ τ C₀ C₁ n):ℚ):=by
 have hx:=s.rank
 rw[←kdt] at hx
 have hy: ∑i∈range H₀,drop D₀ W₀ H₀ (A-1) (B-1) U h i ≤
   ∑i∈range H₀,finrank Ω (aLv g w t A B D₀ W₀ τ C₀ C₁ i):=
  sum_le_sum fun _ hi=>s.grade (mem_range.mp hi)
 have hz:=hx.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hy) (by decide))
 exact_mod_cast hz
theorem dZU.kgA(s:dZU D₀ W₀ H₀ (A-1) (B-1) g w t h τ C₀ C₁ R₀ U)
  {H₁:ℕ}(hu:H₀≤H₁):
  (R₀:ℚ)≤36 * ∑n∈range H₁,(finrank Ω (aLv g w t A B D₀ W₀ τ C₀ C₁ n):ℚ):=by
 refine s.dRb.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
 exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hu)
  (fun _ _ _=>Nat.cast_nonneg _)
set_option maxHeartbeats 250000 in
private lemma kcH{F:R}{e:kbU}(ha:0<A)(hb:0<B)
  (hc:e∈box slots D₀ W₀ ![A-1,B-1]):
  ahl.allowed (ahl.dRf F A B D₀ W₀) 0 0 e:=by
 have ha':e 3≤A-1:=hc.2.2 0
 have hb':e 4≤B-1:=hc.2.2 1
 exact⟨hc.1,hc.2.1,lt_of_le_of_lt ha' (Nat.sub_lt ha Nat.one_pos),
  lt_of_le_of_lt hb' (Nat.sub_lt hb Nat.one_pos)⟩
set_option maxHeartbeats 250000 in
theorem dQQ(F:R)(ha:0<A)(hb:0<B):
  aLv g w t A B D₀ W₀ τ C₀ C₁ i≤ahl.bin (ahl.dRf F A B D₀ W₀) 0 0:=by
 apply le_trans (kev D₀ W₀ slots ![A-1,B-1] (f2w g w t) (dZ9 τ C₀ C₁) (i+1))
 apply restrictSupport_mono
 intro e he
 exact kcH (F:=F) ha hb he
theorem dQR(v:R)(hv:v∈aLv g w t A B D₀ W₀ τ C₀ C₁ i)(z:K)(hz:z∈t):
  dZ2 (dZ9 τ C₀ C₁) (point g w z) v (i+1):=hv.2 _ ⟨z,hz,rfl⟩
end baw.avW.Mixed
end
noncomputable section
namespace ahk.Geo.ahm.ahl
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (ch:Chord r g Γ B₀ V f a s)(agree:∀z∈Γ,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s Γ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)(hA:0<A)(hB:0<B)
  (hi:d₀<5*I₀∨w₀<I₀∨A≤bbf F*I₀∨B≤bbg F*I₀)
  (b:ℕ→ℕ→ℕ→ℚ)
  (hpay:∀i<I₀,dQG (dRf F A B d₀ w₀) i τ (2*h) c cut bb9 M R₀ μ (b i))
  (hsurplus:36*aav (dRf F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
   (aaP S d₀ w₀ J (A-1) (B-1) h:ℚ)):
  Γ.card<M+2900*bb9*bbg F:=by
 obtain⟨nh,U,u⟩:=ke0 (A-1) (B-1) ch agree he hlift fit ht
 have hh:=fit.low
 refine bound l graph asH hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
  (aLv g s Γ A B d₀ w₀ τ (2*h) c) (fun _=>dQQ F hA hB)
  (fun _ _ hv _ hz=>dQR _ hv _ hz) ?_ b hpay (altitude S d₀ w₀ nh) ?_
 · apply dQL
   simpa only[dRf,hx,hy,one_mul,mul_zero,add_zero] using hi
 · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.dRb) (by norm_num)
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
section
variable{i j k τ t c cut p M m n R₀ d e:ℕ}{μ:ℚ}{q:baG}
/-- One rank test for a fixed slice, independent of the remaining normal orders. -/
def aiT(μ:ℚ)(d e m M:ℕ)(pay:ℚ):Prop:=
 ∃u s:ℚ,0≤u∧u<1∧μ*((1-s^2)*d)≤u*m ∧
  aiS.aiR d e m s (cost u) M u∧ticket d e s≤pay
structure Table(q:baG) (i τ c cut p M R₀:ℕ) (μ:ℚ) (b:ℕ→ℕ→ℚ):Prop where
 nonneg:∀j≤limit q i, ∀m<R₀,0≤b j m
 agx:∀j k m:ℕ,j≤k→k≤limit q i→c*(k-j)<τ*(m+1) →
  let r:=q.sizes i k j
  r 1<p∧aiT μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m<R₀ then b j m else 0)
lemma kfs(hc:0<c)(hu:0<τ)(hx:start i τ t cut≤n)
  (hj:j≤ min (limit q i) ((n-start i τ t cut)/c)):
  let k:=min (limit q i) ((n-start i τ t cut)/c)
  let m:=(n-(start i τ t cut+c*j))/τ
  start i τ t cut+c*j+τ*m≤n∧n<start i τ t cut+c*j+τ*(m+1) ∧
   c*(k-j)<τ*(m+1)∧t*i+c*j+τ*(cut+m+1-1)<n+1:=by
 intro k m
 have hk:c*k≤n-start i τ t cut:=by
  rw[mul_comm];exact(Nat.le_div_iff_mul_le hc).mp (min_le_right _ _)
 have hj':c*j≤c*k:=Nat.mul_le_mul_left _ hj
 have hm:τ*m≤n-(start i τ t cut+c*j):=Nat.mul_div_le _ _
 have hm':n-(start i τ t cut+c*j)<τ*(m+1):=by
  rw[mul_comm τ (m+1)];exact(Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
 rw[Nat.mul_sub,Nat.add_sub_cancel,Nat.mul_add τ cut m]
 unfold start at *
 omega
theorem Table.dQ5{b:ℕ→ℕ→ℚ}(tab:Table q i τ c cut bb9 M R₀ μ b)
  (hc:0<c)(hu:0<τ)(hw:q.dQT<bb9)(t:ℕ):
  dQG q i τ t c cut bb9 M R₀ μ b:=by
 refine⟨tab.nonneg,?_⟩
 intro n hn
 let k:=min (limit q i) ((n-start i τ t cut)/c)
 let m:=fun j=>(n-(start i τ t cut+c*j))/τ
 have hk:k≤limit q i:=min_le_left _ _
 have hh (j:ℕ) (hj:j≤k):=kfs (q:=q) hc hu hn hj
 have hp (j:ℕ) (hj:j≤k):=tab.agx j k (m j) hj hk (hh j hj).2.2.1
 have hprice (j:ℕ) (hj:j≤k):=(hp j hj).2
 unfold aiT at hprice
 choose! u s hs using hprice
 have hkd:k≤q.depth i:=hk.trans (min_le_left _ _)
 have hkw:2*k≤q.agE i:=by unfold limit at hk;omega
 let row:Row q i τ t c (n+1) bb9 M μ:=
  ⟨k,fun j=>cut+m j+1,u,s,hkd,hkw,fun j hj=>d4K
   (by unfold baG.agE at hkw;omega),fun j hj=>(hh j hj).2.2.2,
   fun j hj=>(hp j hj).1,fun _ _=>Nat.succ_pos _,fun j hj=>(hs j hj).1,
   fun j hj=>(hs j hj).2.1,fun j hj=>(hs j hj).2.2.1,fun j hj=>(hs j hj).2.2.2.1⟩
 refine⟨row,rfl,?_⟩
 unfold Row.pay charge residual
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
  (fun j hj _=>dZB (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
 apply sum_le_sum
 intro j hj
 have hj':j≤k:=Nat.le_of_lt_succ (mem_range.mp hj)
 refine(hs j hj').2.2.2.2.trans ?_
 have hn':=tab.nonneg j (hj'.trans hk)
 split
 next h=>exact dZA hn' h (hh j hj').1 (hh j hj').2.1
 exact dZB hn' _ _ _
end
section
variable{μ μ' u s v z x y:ℚ}{D E M d e m n p:ℕ}
/-- After the largest shift is reached a single zero-price test suffices
for the entire infinite tail. -/
private lemma kcE{a b L m n:ℚ}(ha:0≤a)(hL:0≤L)(hm:0< m)
  (hmn:m≤n)(hc:a+m*b<L*m^2):a+n*b<L*n^2:=by
 have hb:b<L*m:=by
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only[ha,hc]
 have ht:=mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr hb.le)
 have hn:=mul_nonneg (mul_nonneg hL (hm.le.trans hmn)) (sub_nonneg.mpr hmn)
 linarith only[ht,hn,hc]
structure a4y(μ:ℚ) (D E m M:ℕ) (v u s z:ℚ):Prop where
 positive:0< m
 lo:0≤ s
 hi:s≤1
 start:0≤u
 stop:u<1
 kcI:cost u≤z
 small:μ*((1-s^2)*D)≤u*m
 test:((D:ℚ)*E*(1-s)*(z+2*s)+m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2 ∨
  (D:ℚ)*E*(1-s)*(z+1127/1000*s)+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2) ∨
  (u≤17/250∧0<s ∧
   (D:ℚ)*E*aiS.aiU.factor s+3*m*((D:ℚ)+E)<(M:ℚ)*(m:ℚ)^2)
 pay:ticket D E s≤v
lemma a4y.apply(a:a4y μ D E m M v u s z)(hn:m≤n)(hd:d≤D)(he:e≤E)
  (h0:0≤μ')(hμ:μ'≤μ):aiT μ' d e n M v:=by
 have hμ₀:=h0.trans hμ
 have hx:=a.lo
 have hy:=a.hi
 have hu:=a.start
 have hw:0≤1-s:=sub_nonneg.mpr hy
 have hw':0≤1-s^2:=by nlinarith
 have hz:0≤cost u:=le_trans (by norm_num:(0:ℚ)≤89/10) (le_max_left _ _)
 have hz':=hz.trans a.kcI
 have hn':(m:ℚ)≤n:=Nat.cast_le.mpr hn
 have hd':(d:ℚ)≤D:=Nat.cast_le.mpr hd
 have he':(e:ℚ)≤E:=Nat.cast_le.mpr he
 refine⟨u,s,hu,a.stop,?_,?_,?_⟩
 · refine le_trans ?_ (a.small.trans (mul_le_mul_of_nonneg_left hn' hu))
   gcongr
 · have:=a.kcI
   rcases a.test with (old|dXF)|⟨hsmall,hpos,cut⟩
   · left
     left
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' old)
     gcongr
   · refine Or.inl (Or.inr ⟨le_max_left _ _,hx,hy,?_⟩)
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at dXF
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' dXF)
     gcongr
   · refine Or.inr ⟨hsmall,hpos,hy,Or.inl ?_⟩
     have hf:0≤aiS.aiU.factor s:=mul_nonneg hw (by nlinarith [sq_nonneg s])
     rw[mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at cut
     rw[mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
     refine lt_of_le_of_lt ?_ (kcE (by positivity) (by positivity)
      (Nat.cast_pos.mpr a.positive) hn' cut)
     gcongr
 · apply le_trans _ a.pay
   unfold ticket
   split
   · exact le_rfl
   gcongr
end
section
variable{D T m M p h l q K:ℕ}
def rate(p h:ℕ):ℚ:=((10002+bee h:ℚ)*1000)/(129*p)
def units(D T l:ℕ):ℕ:=
 if l=0 then 0 else D*T*l*l+(T+1)*1024^2
/-- The angular parameters are on lattices of denominators 1024 and 10000.
The price checks are natural-number inequalities throughout. -/
structure apZ(D T m M p h l q K:ℕ):Prop where
 positive:0< m
 power:D<p
 angle:l≤1024
 distance:q<10000
 floor:8900≤K
 ceil:10000*(4000*10000+4001*(10000-q))≤K*(10000-q)^2
 small:(10002+bee h)*1000*D*(1024^2-l^2)*10000≤q*129*p*m*1024^2
 test:(D*T*(1024-l)*(K*1024+2000*l)+(T+1)*m*1000*1024^2<M*m*m*1000*1024^2 ∨
  D*T*(1024-l)*(K*1024+1127*l)+(T+1)*m*3000*1024^2<M*m*m*1000*1024^2) ∨
  (q≤680∧0<l ∧
   D*T*(1024-l)*(8900*1024^2+1000*l^2)+3*((T+1)*m*1000*1024^2)*1024 <
    M*m*m*1000*1024^2*1024+D*T*(1024-l)*(5200*l*1024))
lemma apZ.kcI(a:apZ D T m M p h l q K):
  cost (q/10000)≤(K:ℚ)/1000:=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hf:(8900:ℚ)≤K:=by exact_mod_cast a.floor
 have hc:=Nat.cast_le (α:=ℚ) |>.mpr a.ceil
 push_cast [Nat.cast_sub a.distance.le] at hc
 have hh:0<1-(q:ℚ)/10000:=by linarith
 unfold cost
 refine max_le (by linarith) ?_
 field_simp
 linarith only[hc]
lemma apZ.kga(a:apZ D T m M p h l q K):
  rate p h*((1-((l:ℚ)/1024)^2)*D)≤(q:ℚ)/10000*m:=by
 have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr a.small
 have hs:l^2≤1048576:=Nat.pow_le_pow_left a.angle 2
 push_cast [Nat.cast_sub hs] at hh
 unfold rate
 field_simp
 linarith only[hh]
lemma apZ.khv(a:apZ D T m M p h l q K):
  a4y (rate p h) D (p*T) m (p*M) ((p:ℚ)*units D T l/1024^2) (q/10000) (l/1024) (K/1000):=by
 have hd:(q:ℚ)<10000:=by exact_mod_cast a.distance
 have hD:(D:ℚ)+1≤p:=by exact_mod_cast a.power
 have hl:(l:ℚ)≤1024:=by exact_mod_cast a.angle
 refine⟨a.positive,by positivity,by linarith,by positivity,by linarith,a.kcI,a.kga,?_,?_⟩
 · have hp:=Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
   have h₂:=mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℚ) m)
   rcases a.test with (ht|ht)|⟨hu,hs,ht⟩
   · left
     left
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · left
     right
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     push_cast
     linarith only[h₁,h₂]
   · have hq:(q:ℚ)≤680:=by exact_mod_cast hu
     have hs':(0:ℚ)<l:=by exact_mod_cast hs
     refine Or.inr ⟨by linarith,by positivity,?_⟩
     have hh:=Nat.cast_lt (α:=ℚ) |>.mpr ht
     push_cast [Nat.cast_sub a.angle] at hh
     have h₁:=mul_lt_mul_of_pos_left hh hp
     unfold aiS.aiU.factor
     push_cast
     linarith only[h₁,h₂]
 · unfold ticket units
   by_cases h:l=0
   · simp[h]
   simp only[div_eq_zero_iff,Nat.cast_eq_zero,h,false_or,OfNat.ofNat_ne_zero,ite_false]
   push_cast
   linarith only[hD]
end
section
section
variable{i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g:ℕ}{q:baG}
/-- Maximal shift in a rectangle whose normal level is at most m.
The right endpoint is open, which saves one at exact quotients. -/
def shift(τ₀ c₀ m:ℕ):=(τ₀*(m+1)-1)/c₀
def aL8(q:baG)(i j δ:ℕ):=
 width (q.depth i) (q.agE i) j (min (limit q i-j) δ)
def kgE(B lo hi i g:ℕ):=
 B+hi*(g-i)-lo*(i-g)
def kdS(q:baG)(i j δ:ℕ):=q.depth i-j+4*aL8 q i j δ
theorem shift_le(hratio:τ*c₀≤τ₀*c)(hc:0<c)(h₀:0<c₀)
  (ht:c*(k-j)<τ*(m+1)):k-j≤ shift τ₀ c₀ m:=by
 unfold shift
 apply(Nat.le_div_iff_mul_le h₀).mpr
 have hx:=Nat.mul_lt_mul_of_pos_right ht h₀
 have hy:=Nat.mul_le_mul_right (m+1) hratio
 have hz:(k-j)*c₀<τ₀*(m+1):=by
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only[hx,hy]
 omega
theorem kgF{B:ℕ}(hl:lo≤b)(hu:b≤hi)(hi₀:i₀≤ i)
  (hB:b*i<B)(hg:g≤δ):
  B-b*i-1+b*g+1≤kgE B lo hi i₀ δ:=by
 have h₁:=Nat.mul_le_mul_left b hi₀
 have h₂:=Nat.mul_le_mul_left b hg
 have hB':B-b*i-1+(b*i+1)=B:=by
  rw[Nat.sub_sub,Nat.sub_add_cancel hB]
 unfold kgE
 by_cases h:i₀≤δ
 · have hh:=Nat.mul_le_mul_right (δ-i₀) hu
   rw[Nat.mul_sub] at hh
   rw[Nat.sub_eq_zero_of_le h,mul_zero]
   omega
 · have hh:=Nat.mul_le_mul_right (i₀-δ) hl
   have hx:=Nat.mul_le_mul_left b (by omega:δ≤ i₀)
   rw[Nat.mul_sub b] at hh
   rw[Nat.sub_eq_zero_of_le (by omega:δ≤ i₀),mul_zero,add_zero]
   apply Nat.le_sub_of_add_le
   omega
private lemma kgw{a b c d:ℕ}(h:a≤b)(k:c≤d):a-d≤b-c:=by omega
theorem kf8(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hi₀:i₀≤ i)(hj₀:j₀≤j)(hk:k≤limit q i)(hδ:k-j≤δ):
  let r:=q.sizes i k j
  r 1<p∧r 0≤kdS q i₀ j₀ δ∧r 1+p*r 2≤p*kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ):=by
 have hw:q.agE i≤q.agE i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
 have hd:q.depth i≤q.depth i₀:=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
 let g:=width (q.depth i) (q.agE i) j (k-j)
 have hlim:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
 have hk':k≤limit q i₀:=hk.trans hlim
 have hle:k-j≤ min (limit q i₀-j₀) δ:=le_min (kgw hk' hj₀) hδ
 have hg:g≤aL8 q i₀ j₀ δ:=by
  unfold g aL8 width
  exact min_le_min
   (Nat.add_le_add (kgw hw (Nat.mul_le_mul_left _ hj₀)) (kgw hle hj₀))
   (Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hle))
 have hg':g≤q.dQT+q.dQT/2:=by
  have hw':q.agE i≤q.dQT:=Nat.sub_le _ _
  have hk'':k≤q.dQT/2:=(le_trans hk (min_le_right _ _)).trans (Nat.div_le_div_right hw')
  exact le_trans (min_le_left _ _) (Nat.add_le_add ((Nat.sub_le _ _).trans hw')
   ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk'')))
 have hc:=Nat.mul_le_mul_left q.a hg'
 have ht:=kgF hl hu hi₀ hb hg
 have hr:q.left i+q.a*g<p:=by unfold baG.left;omega
 change q.left i+q.a*g<p∧q.depth i-j+4*g≤kdS q i₀ j₀ δ ∧
  q.left i+q.a*g+p*(q.right i+q.b*g)≤_
 refine⟨hr,?_,?_⟩
 · exact Nat.add_le_add (kgw hd hj₀) (Nat.mul_le_mul_left _ hg)
 refine le_trans ?_ (Nat.mul_le_mul_left p ht)
 rw[Nat.mul_succ]
 unfold baG.right
 omega
end
section
variable{i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h:ℕ}{q:baG}{μ:ℚ}
def dQ8(p x:ℕ):ℚ:=(p:ℚ)*x/1024^2
/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def Covers(q:baG)(lo hi τ₀ c₀ cut p M h i j m v:ℕ):Prop:=
 ∃i₀ j₀ m₀ δ l u K:ℕ,i₀≤ i∧j₀≤j∧m₀≤ m ∧
  (shift τ₀ c₀ m≤δ∨limit q i₀-j₀≤δ) ∧
  let d:=kdS q i₀ j₀ δ
  let e:=kgE q.B lo hi i₀ (aL8 q i₀ j₀ δ)
  apZ d e (cut+m₀+1) M p h l u K∧units d e l≤v
theorem dQ4(hl:lo≤q.b)(hu:q.b≤hi)
  (ha:0<q.A)(ha':q.A+q.a*(q.dQT+q.dQT/2)≤p)(hb:q.b*i<q.B)
  (hc₀:0<c₀)(hc:0<c)(ht:τ*c₀≤τ₀*c)
  (hm:0≤μ)(hr:μ≤rate p h)(b:ℕ→ℕ→ℕ)
  (hcell:∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut p M h i j m
   (if m<R₀ then b j m else 0)):
  Table q i τ c cut p (p*M) R₀ μ (fun j m=>dQ8 p (b j m)):=by
 refine⟨fun _ _ _ _=>by unfold dQ8;positivity,?_⟩
 intro j k m hj hk ad3
 obtain⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩:=hcell j (hj.trans hk) m
 have hs:k-j≤δ:=by
  rcases hδ with hδ|hδ
  · exact(shift_le ht hc hc₀ ad3).trans hδ
  · have hd:q.depth i≤q.depth i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.dQS
    have hw:q.agE i≤q.agE i₀:=
     Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.dQT
    have hx:limit q i≤limit q i₀:=min_le_min hd (Nat.div_le_div_right hw)
    omega
 obtain⟨hA,hD,hE⟩:=kf8 hl hu ha ha' hb hi₀ hj₀ hk hs
 refine⟨hA,?_⟩
 obtain⟨u',s',hu',hl',ha'',hc',hpay⟩:=
  a.khv.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
 refine⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hv
 have h₂:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
  (by norm_num:(0:ℚ)≤1024^2)
 by_cases hh:m<R₀
 · simpa[hh,dQ8] using h₂
 simpa[hh] using h₂
end
end
end
section
open baw baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry
open scoped Classical
variable{q:baG}{i j p I₀ R₀ τ t c cut:ℕ}
def dQO(q:baG)(i j:ℕ):=
 baq (q.dQS+1-q.x*i-j) (q.dQT+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i)
def dQW(q:baG)(I₀:ℕ):= ∑i∈range I₀,dQO q (i+1) 0
def dRd(q:baG):= ∑j∈range (limit q 0),dQO q 0 (j+1)
def kgy(q:baG)(I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 ∑i∈range I₀, ∑j∈range (limit q i+1), ∑m∈range R₀,b i j m
def dQ9(q:baG)(τ t c cut p I₀ R₀:ℕ)(b:ℕ→ℕ→ℕ→ℕ):=
 1024^2*(t*dQW q I₀+τ*cut*dQO q 0 0+c*dRd q)+6*τ*p*kgy q I₀ R₀ b
lemma hHY(q:baG)(i j:ℕ):(dQO q i j:ℚ)=6*dZJ q i j:=by
 unfold dQO dZJ
 rw[←d48];push_cast;rfl
lemma aqa(b:ℕ→ℕ→ℕ→ℕ)(q:baG)(I₀ R₀ p:ℕ):
  (p:ℚ)*kgy q I₀ R₀ b =
   1024^2 * ∑i∈range I₀,volume q i R₀ (fun j m=>dQ8 p (b i j m)):=by
 unfold kgy volume dQ8
 push_cast
 simp only[Finset.mul_sum]
 refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun m _=> ?_
 ring
lemma kgq(b:ℕ→ℕ→ℕ→ℕ)(q:baG)(τ t c cut p I₀ R₀:ℕ):
  (dQ9 q τ t c cut p I₀ R₀ b:ℚ) =
  6*1024^2*aav q τ t c cut I₀ R₀ (fun i j m=>dQ8 p (b i j m)):=by
 have h₁:(dQW q I₀:ℚ)=6*∑i∈range I₀,dZJ q (i+1) 0:=by
  unfold dQW
  simp only[Nat.cast_sum,hHY,mul_sum]
 have h₂:(dRd q:ℚ)=6*∑j∈range (limit q 0),dZJ q 0 (j+1):=by
  unfold dRd
  simp only[Nat.cast_sum,hHY,mul_sum]
 unfold dQ9 aav
 push_cast
 rw[h₁,h₂,hHY]
 linear_combination 6*(τ:ℚ)*aqa b q I₀ R₀ p
lemma bhu{R:ℤ}{b:ℕ→ℕ→ℕ→ℕ}
  (h:36*(dQ9 q τ t c cut p I₀ R₀ b:ℤ)<6*1024^2*R):
  36*aav q τ t c cut I₀ R₀ (fun i j m=>dQ8 p (b i j m))<(R:ℚ):=by
 have hh:36*(dQ9 q τ t c cut p I₀ R₀ b:ℚ)<6*1024^2*(R:ℚ):=by exact_mod_cast h
 rw[kgq] at hh
 linarith only[hh]
end
section
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{s:K}{Γ:Finset K}
variable{d A B τ h c d₀ w₀ cut R₀ I₀ M S J:ℕ}{μ:ℚ}
variable{r:I→K}{B₀ V:Polynomial K}{f:a5j}{a:ℕ}
variable{τ₀ c₀ lo hi top fee:ℕ}
structure dQH(q:baG) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee:ℕ)
  (b:ℕ→ℕ→ℕ→ℕ):Prop where
 tag:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:lo≤q.b
 high:q.b≤hi
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<5*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<c₀
 agt:0<c
 af6:τ*c₀≤τ₀*c
 cost:bb9*M+2900*bb9*q.b≤fee*100000000000000
 cover:∀i<I₀, ∀j≤limit q i, ∀m,Covers q lo hi τ₀ c₀ cut bb9 M top i j m
  (if m<R₀ then b i j m else 0)
 bhu:36*(dQ9 q τ t c cut bb9 I₀ R₀ b:ℤ) <
  6*1024^2*aaP S q.dQS q.dQT J (q.A-1) (q.B-1) h
/-- Natural-number witnesses for the quintic bound. A receipt can use
different corner parameters for the finite grid and for its infinite tail. -/
theorem kcK(l:baC P F d)(graph:bay P F H)(asH:dQI P)
  (hx:bbh F=5)(hy:bbi F=1)(ha:0<bbf F)
  (ha':bbf F≤11000)(hb:0<bbg F)(on₀:On g s P Γ)
  (hprice:dQF (pair g s) Γ μ)(hμ:0≤μ)(hr:μ*35≤1/100)
  (ch:Chord r g Γ B₀ V f a s)(agree:∀z∈Γ,178276≤(marks r (g z)).card)
  (he:(a+891≤B₀.natDegree∧1145≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)(hlift:dQC g s Γ h τ c)
  (fit:Mixed.ajh S d₀ w₀ J h)(ht:2*h≤c)
  (b:ℕ→ℕ→ℕ→ℕ)(hprice':μ≤rate bb9 top)
  (rc:dQH (dRf F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b):
  Γ.card<fee*100000000000000:=by
 have hc:=rc.agt
 have hτ:=hc.trans_le hlift.2.1
 refine lt_of_lt_of_le ?_ rc.cost
 refine count l graph asH hx hy ha ha' hb on₀ hprice hμ hr ch agree he hlift fit ht
  rc.tag rc.span rc.dQY (fun i j m=>dQ8 bb9 (b i j m)) ?_ (bhu rc.bhu)
 intro i hi'
 exact(dQ4 rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.agt rc.af6
  hμ hprice' (b i) (rc.cover i hi')).dQ5 hc hτ rc.char (2*h)
end
end ahk.Geo.ahm.ahl
end
noncomputable section
namespace ahk.Geo.ahm.ahl.Page
section
section
open baw.baA Gauss MvPolynomial Module Finset
open abk.Geometry ProximityPrize.Benchmark
open scoped Classical
variable{a:Page}{q:baG}{D T m l i j i₀ j₀ n δ:ℕ}
theorem kcW(x y:ℕ)(hy:0<y):x≤kcV x y*y:=by
 unfold kcV
 have h:=(Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
 rw[Nat.succ_mul] at h
 omega
theorem kgu(hm:0< m)(ht:a.kgt D T m l=true):
  ∃q K:ℕ,apZ D T m a.M bb9 a.top l q K:=by
 let q:=kcV ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
 let y:=10000-q
 let K:=max 8900 (kcV (10000*(4000*10000+4001*y)) (y^2))
 simp only[kgt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
 obtain⟨⟨⟨hd,hl⟩,hq⟩,ht⟩:=ht
 rw[or_comm] at ht
 refine⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
 · have hy:0<y:=Nat.sub_pos_of_lt hq
   exact le_trans (kcW _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
 · have hx:=kcW ((10002+bee a.top)*1000*D*(1024^2-l^2)*10000)
    (129*2130706433*m*1024^2) (by positivity)
   change _≤q*129*2130706433*m*1024^2
   simpa only[q,mul_assoc] using hx
 · rcases ht with (h|h)|h
   · exact Or.inl (Or.inl h)
   · left
     right
     change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2)<a.M*m*m*1000*1024^2 at h
     linarith only[h]
   · exact Or.inr h
structure Matches(a:Page) (q:baG):Prop where
 five:q.x=5
 linear:q.y=1
 total:q.dQS=a.D
 agE:q.dQT=a.W
 tags:q.B=a.B
def cap(a:Page)(i:ℕ):=min (a.D-5*i) ((a.W-i)/2)
theorem Matches.max(h:a.Matches q)(i:ℕ):limit q i=a.cap i:=by
 simp only[limit,cap,baG.depth,baG.agE,h.five,h.linear,h.total,h.agE,one_mul]
def kfd(a:Page)(q:baG)(i j n v:ℕ):=
 Covers q a.lo a.hi a.τ a.c a.cut bb9 a.M a.top i j n v
theorem kf9(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(hm:m≤n)
  (hd:δ≤a.cap i₀-j₀)(hd':shift a.τ a.c n≤δ∨a.cap i₀-j₀≤δ)
  (ht:a.anp i₀ j₀ m δ l<aPM):
  a.kfd q i j n (a.anp i₀ j₀ m δ l):=by
 let x:=a.D-5*i₀-j₀
 let y:=a.W-i₀-2*j₀
 let g:=min (y+(δ-j₀)) (x+2*δ)
 let D:=x+4*g
 let T:=a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
 have hx:aL8 q i₀ j₀ δ=g:=by
  simp only[aL8,h.max,min_eq_right hd,width,baG.agE,baG.depth,h.total,h.agE,h.five,h.linear,one_mul]
  rfl
 have hy:kdS q i₀ j₀ δ=D:=by rw[kdS,hx,baG.depth,h.total,h.five]
 have hz:kgE q.B a.lo a.hi i₀ (aL8 q i₀ j₀ δ)=T:=by rw[hx,h.tags];rfl
 have ht':a.kgt D T (a.cut+m+1) l=true:=by
  change (if a.kgt D T (a.cut+m+1) l then units D T l else aPM)<aPM at ht
  split at ht
  · assumption
  exact False.elim ((lt_irrefl aPM) ht)
 obtain⟨u,K,hs⟩:=kgu (Nat.succ_pos _) ht'
 refine⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw[h.max];exact hd',?_⟩
 dsimp only
 rw[hy,hz]
 refine⟨hs,?_⟩
 change units D T l≤ if a.kgt D T (a.cut+m+1) l then units D T l else aPM
 rw[ite_eq_left ht']
end
section
open Finset
open scoped Classical
variable{a:Page}{q:baG}{i j i₀ j₀ m n u v:ℕ}
def length(a:Page):=144*a.step
def gaW(a:Page)(q:baG)(i j m v:ℕ):Prop:=
 ∃b:ℕ→ℕ,(∑k∈range a.length,b k)≤v ∧
  ∀k,m≤k→a.kfd q i j k (if k<a.length then b k else 0)
theorem kfd.mono(h:a.kfd q i j n u)(hu:u≤v):a.kfd q i j n v:=by
 obtain⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩:=h
 exact⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩
theorem gaW.extend(h:a.gaW q i j (m+a.step) v)(hm:m+a.step≤a.length)
  (hs:∀k,m≤k→k< m+a.step→a.kfd q i j k u):
  a.gaW q i j m (a.step*u+v):=by
 obtain⟨b,hb,hd⟩:=h
 let r:=fun k=>if k∈Ico m (m+a.step) then u else 0
 refine⟨fun k=>r k+b k,?_,?_⟩
 · rw[sum_add_distrib]
   refine Nat.add_le_add ?_ hb
   unfold r
   rw[←sum_filter]
   have hx:(range a.length).filter (fun k=>k∈Ico m (m+a.step))=Ico m (m+a.step):=by
    ext k
    simp only[mem_filter,mem_range,mem_Ico]
    omega
   rw[hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
 intro k hk
 by_cases h:k< m+a.step
 · rw[ite_eq_left (h.trans_le hm)]
   apply(hs k hk h).mono
   dsimp only[r]
   rw[ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
   omega
 refine(hd k (by omega)).mono ?_
 split
 · exact Nat.le_add_left _ _
 · exact le_rfl
theorem aSh(h:a.Matches q)(hi:i₀≤ i)(hj:j₀≤j)(ha:0<a.step)
  (f m z aE7:ℕ)(hm:m+f*a.step≤a.length)
  (ht:a.scan i₀ j₀ f m z aE7<aPM):
  a.gaW q i j m (a.scan i₀ j₀ f m z aE7):=by
 induction f generalizing m z aE7 with
 | zero=>rw[scan] at ht;exact False.elim ((lt_irrefl _) ht)
 | succ f ih=>
  let t:=a.cap i₀-j₀
  let δ:=min t ((a.τ*(m+a.step)-1)/a.c)
  rw[scan] at ht ⊢
  by_cases hz:z=1
  · simp only[hz,ite_true] at ht ⊢
    refine⟨fun _=>0,by simp,?_⟩
    intro k hk
    simp only[ite_self]
    have hy:=kf9 h hi hj hk (le_rfl:t≤a.cap i₀-j₀) (Or.inr le_rfl) ht
    have he:a.anp i₀ j₀ m t 0=0:=by
     change a.anp i₀ j₀ m t 0<aPM at ht
     simp only[anp,ite_true] at ht ⊢
     split at ht
     next hx=>simp only[hx,ite_true]
     exact False.elim ((lt_irrefl _) ht)
    rwa[he] at hy
  · simp only[hz,ite_false] at ht ⊢
    rw[Nat.succ_mul] at hm
    have hs:a.anp i₀ j₀ m δ (z%2048)<aPM:=
     lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
    refine gaW.extend (ih (m+a.step) (advance z aE7) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
     (by omega) ?_
    intro k hk hk'
    refine kf9 h hi hj hk (min_le_left _ _) ?_ hs
    have hh:shift a.τ a.c k≤(a.τ*(m+a.step)-1)/a.c:=
     Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
    unfold cap
    omega
end
end
section
open Finset
open scoped Classical
section
variable{a:Page}{q:baG}{i j x m v:ℕ}
def least(a:Page)(q:baG)(i j:ℕ):=
 sInf {v | a.gaW q i j 0 v∨aPM≤v}
theorem kd8(h:a.least q i j<aPM):a.gaW q i j 0 (a.least q i j):=by
 have hne:{v | a.gaW q i j 0 v∨aPM≤v}.Nonempty:=⟨aPM,Or.inr le_rfl⟩
 exact(show a.gaW q i j 0 (a.least q i j)∨aPM≤a.least q i j from
  Nat.sInf_mem hne).resolve_right h.not_ge
theorem least_le(h:a.Matches q)(ha:0<a.step)(hi:i≤x){y:ℕ}(hj:j≤y)(z:ℕ):
  a.least q x y≤a.scan i j 144 0 z 0:=by
 apply Nat.sInf_le
 by_cases hn:a.scan i j 144 0 z 0<aPM
 · exact Or.inl (aSh h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
 exact Or.inr (le_of_not_gt hn)
theorem kgH{n j r w u:ℕ}(f:ℕ→ℕ)(hn:n≤u)
  (h:∀y,j≤y→f y≤w):
  ∑y∈Ico j n,f y≤w*min r (u-j) + ∑y∈Ico (j+r) n,f y:=by
 by_cases hj:j≤n
 · let b:=min (j+r) n
   have hb:j≤b:=le_min (Nat.le_add_right _ _) hj
   have hc:b≤n:=min_le_right _ _
   rw[←sum_Ico_consecutive _ hb hc]
   apply Nat.add_le_add
   · calc
      _≤ ∑_∈Ico j b,w:=sum_le_sum fun _ hy=>h _ (mem_Ico.mp hy).1
      _=w*(b-j):=by rw[sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
      _≤_:=Nat.mul_le_mul_left w (by unfold b;omega)
   · by_cases ht:j+r≤n
     · simp[b,min_eq_left ht]
     simp[b,min_eq_right (le_of_not_ge ht)]
 · rw[Ico_eq_empty_of_le (by omega:n≤j),sum_empty]
   exact Nat.zero_le _
theorem kcd(a:Page)(hi:i≤x):a.cap x≤a.cap i:=by
 unfold cap;omega
theorem kfN(h:a.Matches q)(ha:0<a.step)(hi:i≤x)(w:List ℕ)(j:ℕ)
  (hr:a.row i j w<aPM):
  (∑y∈Ico j (a.cap x+1),a.least q x y)*min a.di (a.stop-i)≤a.row i j w:=by
 induction w generalizing j with
 | nil=>
  rw[row] at hr ⊢
  split at hr
  next hh=>
   have hx:a.cap i<j:=hh
   rw[Ico_eq_empty_of_le (Nat.succ_le_of_lt ((kcd a hi).trans_lt hx)),sum_empty,zero_mul]
   exact Nat.zero_le _
  exact False.elim ((lt_irrefl _) hr)
 | cons z zs ih=>
  rw[row] at hr ⊢
  have hh:=kgH (r:=a.dj) (a.least q x) (Nat.succ_le_succ (kcd a hi))
   (fun y hy=>least_le h ha hi (j:=j) hy z)
  refine le_trans (Nat.mul_le_mul_right _ hh) ?_
  rw[Nat.add_mul]
  exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
   (ih _ ((Nat.le_add_left _ _).trans_lt hr))
end
section
variable{a:Page}{q:baG}{i j k u v:ℕ}
def line(a:Page)(q:baG)(i:ℕ):= ∑y∈range (a.cap i+1),a.least q i y
theorem ked(h:a.Matches q)(ha:0<a.step)(w:List ℕ)(i:ℕ)
  (hr:a.row i 0 w<aPM):
  ∑x∈Ico i (min a.stop (i+a.di)),a.line q x≤a.row i 0 w:=by
 let n:=min a.di (a.stop-i)
 have hn: #(Ico i (min a.stop (i+a.di)))=n:=by rw[Nat.card_Ico];unfold n;omega
 by_cases h₀:n=0
 · rw[card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
 apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
 rw[Finset.sum_mul]
 calc
  _≤ ∑_∈Ico i (min a.stop (i+a.di)),a.row i 0 w:=by
   apply sum_le_sum
   intro x hx
   have hh:=kfN h ha (mem_Ico.mp hx).1 w 0 hr
   have he:Ico 0 (a.cap x+1)=range (a.cap x+1):=by ext;simp
   rw[he] at hh
   exact hh
  _=_:=by rw[sum_const,hn,smul_eq_mul,mul_comm]
theorem kfO(h:a.Matches q)(ha:0<a.step)(w:List (List ℕ))(i:ℕ)
  (hr:a.rows i w<aPM):
  ∑x∈Ico i (min a.stop (i+a.di*w.length)),a.line q x≤a.rows i w:=by
 induction w generalizing i with
 | nil=>
  rw[List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
  exact Nat.zero_le _
 | cons w ws ih=>
  rw[rows] at hr ⊢
  have h₁:=ked h ha w i ((Nat.le_add_right _ _).trans_lt hr)
  have h₂:=ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
  rw[List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
  by_cases ht:i+a.di≤a.stop
  · rw[min_eq_right ht] at h₁
    rw[←sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
    exact Nat.add_le_add h₁ h₂
  · rw[min_eq_left (by omega:a.stop≤ i+a.di+a.di*ws.length)]
    rw[min_eq_left (by omega:a.stop≤ i+a.di)] at h₁
    exact h₁.trans (Nat.le_add_right _ _)
def dQz(a:Page)(i j v:ℕ):Prop:=
 i≤j∧ ∀q,a.Matches q→ ∑x∈Ico i j,a.line q x≤v
theorem gather(w:List (List ℕ))
  (ht:a.rows i w≤v∧v<aPM∧0<a.step∧i≤j∧j≤a.stop∧j≤ i+a.di*w.length):
  a.dQz i j v:=by
 obtain⟨h,hv,ha,hij,hj,hk⟩:=ht
 refine⟨hij,fun q hq=>le_trans ?_ ((kfO hq ha w i (h.trans_lt hv)).trans h)⟩
 apply sum_le_sum_of_subset
 intro x hx
 simp only[mem_Ico,lt_min_iff] at hx ⊢
 omega
theorem dQz.append(h:a.dQz i j u)(h':a.dQz j k v):a.dQz i k (u+v):=by
 refine⟨h.1.trans h'.1,fun q hq=> ?_⟩
 rw[←sum_Ico_consecutive _ h.1 h'.1]
 exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)
theorem d06.dLS(h:a.d06 i j v):a.dQz i j v:=by
 induction h with
 | gather w ht=>exact Page.gather w ht
 | append _ _ hl hr=>exact hl.append hr
end
section
variable{a:Page}{q:baG}{i j k u v I₀:ℕ}
theorem dQz.aEm(h:a.dQz 0 a.stop v)(hv:v<aPM)
  (hq:a.Matches q)(hi:I₀≤a.stop):
  ∃b:ℕ→ℕ→ℕ→ℕ,kgy q I₀ a.length b≤v ∧
   ∀i<I₀, ∀j≤limit q i, ∀m,a.kfd q i j m (if m<a.length then b i j m else 0):=by
 have hh: ∑x∈range I₀,a.line q x≤v:=by
  refine le_trans ?_ (h.2 q hq)
  apply sum_le_sum_of_subset
  intro x hx
  exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
 have aKV (i:ℕ) (hi:i<I₀) (j:ℕ) (hj:j≤limit q i):
   a.gaW q i j 0 (a.least q i j):=by
  rw[hq.max] at hj
  have hx:a.line q i≤ ∑x∈range I₀,a.line q x:=
   single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr hi)
  have hy:a.least q i j≤a.line q i:=
   single_le_sum (f:=a.least q i) (fun _ _=>Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact kd8 (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
 unfold gaW at aKV
 choose! b hb hc using aKV
 refine⟨b,?_,fun i hi j hj m=>hc i hi j hj m (Nat.zero_le _)⟩
 apply le_trans _ hh
 apply sum_le_sum
 intro i hi
 unfold line
 rw[←hq.max]
 exact sum_le_sum fun j hj=>hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))
open baw.avW.Mixed baw.avW ProximityPrize.Benchmark
variable{h J S τ c fee:ℕ}
structure Within(a:Page) (q:baG) (τ c I₀ fee:ℕ):Prop where
 dQ2:a.Matches q
 positive:0<q.A
 span:0<q.B
 char:q.dQT<bb9
 budget:q.A+q.a*(q.dQT+q.dQT/2)≤bb9
 low:a.lo≤q.b
 high:q.b≤a.hi
 bound:I₀≤a.stop
 active:∀i<I₀,q.b*i<q.B
 dQY:q.dQS<5*I₀∨q.dQT<I₀∨q.A≤q.a*I₀∨q.B≤q.b*I₀
 steps:0<a.c
 agt:0<c
 af6:τ*a.c≤a.τ*c
 cost:bb9*a.M+2900*bb9*q.b≤fee*100000000000000
def dRe(a:Page)(q:baG)(τ t c I₀ v:ℕ):=
 1024^2*(t*dQW q I₀+τ*a.cut*dQO q 0 0+c*dRd q)+6*τ*bb9*v
theorem dQz.dHd(ok:a.dQz 0 a.stop v)(hv:v<aPM)(fit:a.Within q τ c I₀ fee)
  (hs:36*(a.dRe q τ (2*h) c I₀ v:ℤ) <
   6*1024^2*baw.avW.Mixed.aaP S q.dQS q.dQT J (q.A-1) (q.B-1) h):
  ∃b,dQH q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b:=by
 obtain⟨b,hb,hc⟩:=ok.aEm hv fit.dQ2 fit.bound
 refine⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.dQY,
  fit.steps,fit.agt,fit.af6,fit.cost,hc,?_⟩
 have hh:dQ9 q τ (2*h) c a.cut bb9 I₀ a.length b≤a.dRe q τ (2*h) c I₀ v:=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end
end
end ahk.Geo.ahm.ahl.Page
end
