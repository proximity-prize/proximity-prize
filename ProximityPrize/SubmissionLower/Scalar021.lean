-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Ideal
import ProximityPrize.SubmissionLower.Scalar020
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option linter.all false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
open aaa
noncomputable section
namespace aaa
open Finset abk.Geometry abk.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:aeH E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:aeQ}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
namespace aae
open MvPolynomial
variable{b₀ u₀:ℕ}{w₀:K→ℕ}{a₀:ℚ}
 [CharP E 2130706433]
def tJF(s v:ℕ):ℕ:=
 if v≤ s∧25≤v∧s≤438∧73690≤Trace.tJt s v then Trace.tJt s v*73340+117765 else 8637002865
theorem tJG(s v:ℕ):0<tJF s v:=by
 unfold tJF
 split<;>omega
theorem tJE(hm:Model B₀ R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T i₀ n)
  (hlist:∀ ⦃z⦄,z∈f.aaR→(f.g z).natDegree≤131071)
  (hr:r.Valid b.d)(hd:afT k d ι n)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (hz:∀z∈T, ∀i:Coord,i₀< i→j₀ z i=0)
  (hs:af0 B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤229)(hR:aeU k R):
  aeR (B₀.aeX E) (Ideal.span {R}) T j₀ (fun _=>1) 2 ((tJF s v₀:ℚ)/(6:ℚ)^2):=by
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.agv,hm.law.index,ha⟩
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hc₀:=hr.aay.2.2.2.1
 let q:bhy:=
  ⟨f.r,f.g,f.aaR,f.many,f.mass,fun hz=>(hlist hz).trans Dp,f.inj⟩
 obtain⟨L⟩:=q.basis
 obtain⟨rL,hrL⟩:=bjX.valid L.range
 have ht:=hrL.aay.2.2.2.2.2.1
 have hxL:=hrL.aay.2.2.1
 have hx:=hr.aay.2.2.1
 have hn:=hd.length
 intro P hP hprime hdim
 let U:=agn P T j₀
 let C₀:=(r.c+1:ℚ)/6
 have hpos:0<(Trace.tJt s v₀:ℚ):=by
  exact_mod_cast (show 0<Trace.tJt s v₀ by unfold Trace.tJt;decide)
 let A:ℚ:=if v₀≤ s∧25≤v₀∧s≤438∧73690≤Trace.tJt s v₀ then ((Trace.tJt s v₀:ℚ)*73340)/6^2 else C₀*((rL.agK:ℚ)/6)
 have hc':(r.c:ℚ)+1≤117765:=by exact_mod_cast (show r.c+1≤117765 by have:=hr.anE;omega)
 have ha':C₀*(45000/6)≤A:=by
  unfold A
  split
  · rename_i ad3
    have hmin:(73690:ℚ)≤Trace.tJt s v₀:=by exact_mod_cast ad3.2.2.2
    unfold C₀
    linarith only[hc',hmin]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
   (by exact_mod_cast (show 45000≤rL.agK by omega)) (by norm_num)) (by unfold C₀;positivity)
 have hent:A+C₀*(1/6)≤(tJF s v₀:ℚ)/6^2:=by
  unfold tJF A
  split
  · unfold C₀;push_cast;linarith only[hc']
  have hcap:(rL.agK:ℚ)+1≤73341:=by
   exact_mod_cast (show rL.agK+1≤73341 by have:=hrL.tJu;omega)
  have hb':=mul_le_mul hc' hcap (by positivity) (by positivity)
  unfold C₀;push_cast;linarith only[hb']
 have hdirect:A≤(tJF s v₀:ℚ)/6^2:=le_trans (le_add_of_nonneg_right
  (by unfold C₀;positivity)) hent
 let M:=coeff (B₀.aeX E) P 2
 have hm₀:0≤M:=amq hdim.le
 have hC:0≤C₀:=by unfold C₀;positivity
 have hU:U⊆T:=ago
 have hv (z:K) (hu:z∈U):j₀ z∈zeroLocus E P:=(agr.mp hu).2
 have h:=hj.sub hU (le_refl i₀)
 have hc:=((h.curve hl hvar (by omega:b₀<2130706433) hs hb hw hr (by omega) (by omega)).restrict hP)
 have hbase:=hP (Ideal.mem_span_singleton_self R)
 rw[←agp]
 by_cases hh:Cap (load P U j₀ (fun _=>1)) 2 (A*M)
 · exact af5 hh (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hdirect hm₀)
 have he:afQ B₀ P U j₀ s v₀ 6 C₀ 45000:=
  ⟨hprime,hdim,hv,hs.pos,hs.horizontal,hs.vertical,hC,hc,fun h₀=>
   hh (af5 h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
 have htop (i:Coord) (hi':i₀< i):MvPolynomial.X i∈P:=by
  apply he.contains (hs.avy _) (t:=1) Dp
  · rw[totalDegree_X];omega
  intro z hu
  rw[afF,aeval_eq_eval,eval_X,hz _ (hU hu) _ hi']
 have h₃:=htop 3 hi
 have ha₂:active R 2:=fun a ha'=>(ha _ ha').trans (by omega)
 have hi₂:i₀=2:=by
  by_contra hne
  have hh':i₀<2:=by omega
  have hm':=Plane.bpj hprime hdim h₃ hm.prime hbase ha₂ (htop 2 hh')
   (by simp[active])
  obtain⟨F,hf⟩:=Ideal.mem_span_singleton.mp hm'
  have hh'':=congrArg (pderiv 2) hf
  rw[pderiv_X_self,pderiv_mul,ha.silent hh',zero_mul,zero_add] at hh''
  exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hh''⟩)
 subst i₀
 have hsep:pderiv 2 R∉P:=fun h'=>
  afh (aoT (hl.agv.trans_lt (by omega:b₀<2130706433)) hvar)
   (Plane.bpj hprime hdim h₃ hm.prime hbase ha₂ h' (acB ha₂))
 let S:=U.filter (fun z=>eval (j₀ z) (pderiv 2 R)≠0)
 have hS:S⊆U:=filter_subset _ _
 have hcap:Cap (load P S j₀ (fun _=>1)) 2 (A*M):=by
  by_contra h'
  have he':afQ B₀ P S j₀ s v₀ 6 C₀ 45000:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,fun h₀=>
    h' (af5 h₀ (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ha' hm₀))⟩
  have hj':bj1 q ι (ν Polynomial.X) d j₀ S 2 n:=by
   have j:=h.sub hS le_rfl
   exact⟨j.constant,j.unit,j.char,j.ae6,j.inside,j.values,j.init,j.aeW⟩
  have hreg (z:K) (hu:z∈S):(f3u d R).Regular d (j₀ z):=by
   have hm':eval (j₀ z) R=0:=by
    rw[←aeval_eq_eval];exact hv z (hS hu) _ hbase
   have heq:an8 2 (j₀ z)=j₀ z:=by
    funext i
    unfold an8
    split
    · rfl
    exact(hz _ (hU (hS hu)) _ (by omega)).symm
   have ha':=(hj'.aeW z hu).regular ha hm' (mem_filter.mp hu).2
   rwa[heq] at ha'
  have h₁:(f3u d R).Small B₀.S s:=by
   rw[hs.first];exact hl.first hs.agv hb
  have h₂:(f3u d R).Small B₀.T v₀:=by
   rw[hs.second];exact hl.second hw
  have htan:=Plane.tangent (d:=d) hprime hdim h₃ hm.prime hbase ha
  obtain⟨κ',hι⟩:=hd.inclusion
  have amP:6*v₀≤B₀.a:=hs.vertical.trans hm.agE.flat.le
  have hneq:(f3u d R).bj4 d L ι (ν Polynomial.X) n rL.x∉P:=by
   intro hsing
   have hg:tJr P S L ι (ν Polynomial.X) d j₀ n rL B₀ 6 s v₀ R 45000 r.c:=
    ⟨he',hj',h₃,hbase,hsep,hreg,h₁,h₂,htan,hsing⟩
   refine hg.tJv hc₀ le_rfl hι hd.deriv hd.char hrL (by omega) hd.upper hs.index Dp
    Dp hs.second ?_ hs.vertical hR
    (af8 hbase hR hm.prime (aCv hm.prime (ha.silent Dp)) h₃
     (Or.inl (Plane.f3B k)))
   intro i
   rw[hs.first,mul_one]
   exact amP
  apply hneq
  by_cases hsp:v₀≤ s∧25≤v₀∧s≤438∧73690≤Trace.tJt s v₀
  · have hc₂:=Trace.agH hj' hs hι hd.deriv hd.char hrL (by omega) hd.upper Dp
     Dp amP hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2 hprime hdim h₃ htan h₁ h₂ hreg hbase hm.prime
     (hm.law.agv.trans hdeg) hR ha (fun z hz=>(mem_filter.mp hz).2) hneq
    have hm':((Trace.tJt s v₀:ℚ)/(6:ℚ))*(rL.agK/6)≤A:=by
     rw[show A=((Trace.tJt s v₀:ℚ)*73340)/6^2 from if_pos hsp]
     linarith only[mul_le_mul_of_nonneg_left
      (show(rL.agK:ℚ)≤73340 by exact_mod_cast hrL.tJu) hpos.le]
    have agl:afQ B₀ P S j₀ s v₀ 6 ((Trace.tJt s v₀:ℚ)/(6:ℚ)) rL.agK:=
     ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,
      by positivity,hc₂,fun h₀=>h' (af5 h₀ (fun _=>le_rfl)
       (mul_le_mul_of_nonneg_right hm' hm₀))⟩
    exact agl.tJC hrL (by omega) hj' hreg rfl h₁ h₂
  rw[show A=C₀*((rL.agK:ℚ)/6) from if_neg hsp] at h'
  have agl:afQ B₀ P S j₀ s v₀ 6 C₀ rL.agK:=
   ⟨hprime,hdim,fun z hu=>hv z (hS hu),hs.pos,hs.horizontal,hs.vertical,hC,hc.sub hS,h'⟩
  exact agl.tJC hrL (by omega) hj' hreg rfl h₁ h₂
 have he':=hc.discard (d:=2) hC Dp le_rfl hprime hdim hsep
  (hl.allowed hs hb hw) (a:=A) hcap
 exact af5 he' (fun _=>le_rfl) (mul_le_mul_of_nonneg_right hent hm₀)
theorem Model.tJD{j:Coord}
  (hm:Model B₀ R b₀ u₀)
  (hj:afR f ι (ν Polynomial.X) d j₀ T 3 n)
  (hlist:∀ ⦃z⦄,z∈f.aaR→(f.g z).natDegree≤131071)
  (hr:r.Valid b.d)(hd:afT k d ι n)(hR:aeU k R)
  (hvar:i₀∈R.vars)(ha:active R i₀)(hi:i₀<3)
  (ht:T.Nonempty)(he:∀z∈T,eval (j₀ z) R=0)
  (hs:af0 B₀ 6 s v₀)(hb:2*(b₀-1)≤ s)(hw:2*(u₀-i₀.val)+1≤v₀)
  (hdeg:b₀≤229)(hij:i₀<j):
  (T.card:ℚ)≤((tJF s v₀:ℚ)/(6:ℚ)^2)*mixed B₀.a B₀.b b₀ u₀ 1 j.val:=by
 have hn:=hd.length
 have h₀:=aCl hj i₀
 have hl:Law R i₀ b₀ u₀:=⟨hm.law.agv,hm.law.index,ha⟩
 have hc:=hr.aay.2.2.2.1
 have hβ:=hr.aay.2.2.2.2.2.2.2.2.2.1
 have hchar:b₀<2130706433:=by omega
 have hscene:B₀.aeS R T (an8 i₀ ∘ j₀) (fun _=>1)
   (((tJF s v₀:ℚ)/(6:ℚ)^2)) ((r.c+1:ℚ)/6):=by
  refine⟨hm.prime,hm.agE.toStandard,?_,?_,?_,?_,by have:=tJG s v₀;positivity,by positivity⟩
  · intro z hz
    rw[afF,aeval_eq_eval,Function.comp_apply,aoh (aca.mpr ha),he _ hz]
  · simpa using card_pos.mpr ht
  · exact tJE hm h₀ @hlist hr hd hvar ha hi
     (by intro z _ i hi';simp[an8,hi'.not_ge]) hs hb hw hdeg hR
  simpa only[Nat.cast_ofNat] using h₀.curve hl hvar hchar hs hb hw hr (by omega) (by omega)
 have hf:MvPolynomial.X j∈B₀.frame E 1 j.val:=by
  rw[B₀.azZ,hs.first,hs.second]
  exact⟨abo.var _,abo.var _⟩
 have hout:MvPolynomial.X j∉Ideal.span {R}:=by
  intro hmem
  obtain⟨F,heq⟩:=Ideal.mem_span_singleton.mp hmem
  have hpd:=congrArg (pderiv j) heq
  rw[pderiv_X_self,pderiv_mul,ha.silent hij,zero_mul,zero_add] at hpd
  exact hm.prime.not_isUnit (isUnit_of_dvd_one ⟨_,hpd⟩)
 have hh:=hm.aCA hscene hout hf
 simpa[an8,hij.not_ge] using hh
end aae
end aaa
end
noncomputable section
namespace ce2.aeP
open aaa.aeP
section
open Finset
open scoped Classical
variable{i j x n m N e:ℕ}{h k c d p q y r s z a b t:ℚ}
open aaa.aae
open aae
def aFk(a w c:ℕ):= ∑g∈range (w/3+1),
 ∑k∈range ((w-3*g)/2+1), ∑j∈range (w-3*g-2*k+1),
  (a+1-(c+(1*g+k+j)))
theorem aEx(a w c d:ℕ):
  aDc a w c d=if d≤w then aFk a (w-d) c else 0:=by
 unfold aDc aFk
 by_cases hd:d≤w
 · rw[if_pos hd]
   by_cases hc:c≤a
   · rw[if_pos ⟨hc,hd⟩,azx (aBX aCj) (aBY aCj)
      (show 0<3 by decide)]
     unfold raw
     refine sum_congr rfl fun g _=>sum_congr rfl fun k _=>sum_congr rfl fun j _=> ?_
     omega
   rw[if_neg (by simp[hc])]
   symm
   refine sum_eq_zero fun g _=>sum_eq_zero fun k _=>sum_eq_zero fun j _=> ?_
   omega
 simp[hd]
theorem aEy{c c':ℕ}(h:c≤c')(a w d:ℕ):
  aDc a w c' d≤aDc a w c d:=by
 rw[aEx,aEx]
 split_ifs
 · exact sum_le_sum fun _ _=>sum_le_sum fun _ _=>
    sum_le_sum fun _ _=>Nat.sub_le_sub_left (Nat.add_le_add_right h _) _
 exact le_rfl
theorem aE1{b b':ℕ}(h:b≤b')(a w u r t z N:ℕ):
  aDE a w b' u r t z N≤aDE a w b u r t z N:=
 sum_le_sum fun j _=>aEy (Nat.add_le_add_left (Nat.mul_le_mul_left (j+1) h) _) _ _ _
theorem aFi{c l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(c:ℚ)=p*l+q*v)(a:ℕ):
  ((a-c:ℕ):ℚ)≤p*((a-l:ℕ):ℚ)+q*((a-v:ℕ):ℚ):=by
 by_cases h:c≤a
 · rw[Nat.cast_sub h,hb]
   have h₁:(a:ℚ)≤l+((a-l:ℕ):ℚ):=by
    exact_mod_cast (show a≤l+(a-l) by omega)
   have h₂:(a:ℚ)≤v+((a-v:ℕ):ℚ):=by
    exact_mod_cast (show a≤v+(a-v) by omega)
   linarith only[mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq,
    congrArg (fun y=>y*(a:ℚ)) hs]
 rw[Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
 positivity
theorem aEw{c l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(c:ℚ)=p*l+q*v)(a w d:ℕ):
  (aDc a w c d:ℚ)≤p*aDc a w l d+q*aDc a w v d:=by
 rw[aEx,aEx,aEx]
 split_ifs
 · unfold aFk
   simp only[Nat.cast_sum]
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun g _=> ?_
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun k _=> ?_
   rw[mul_sum,mul_sum,←sum_add_distrib]
   refine sum_le_sum fun j _=>aFi hp hq hs ?_ _
   simp only[Nat.cast_add,hb,Nat.cast_mul,Nat.cast_one,one_mul]
   linarith only[congrArg (fun y=>y*((g:ℚ)+k+j)) hs]
 simp
theorem aE0{b l v:ℕ}(hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (hb:(b:ℚ)=p*l+q*v)(a w u r t z N:ℕ):
  (aDE a w b u r t z N:ℚ) ≤
   p*aDE a w l u r t z N+q*aDE a w v u r t z N:=by
 unfold aDE aDR
 simp only[Nat.cast_sum]
 rw[mul_sum,mul_sum,←sum_add_distrib]
 refine sum_le_sum fun j _=>aEw hp hq hs ?_ _ _ _
 simp only[Nat.cast_add,Nat.cast_mul,hb]
 linarith only[congrArg (fun y=>y*((j+1-z:ℕ):ℚ)*r) hs]
end
section
open aaa.aae
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{v l:ℕ}{p₀ q₀ s s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)
theorem aEr(hh:0<h₁)(hg:0<h₂)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (eh:h=p₀*h₁+q₀*h₂):0<h:=by
 rw[eh]
 rcases hp.eq_or_lt with h₀|h₀
 · subst p₀
   simp only[zero_add] at hs
   simpa[hs] using hg
 positivity
theorem aEq(h₀:h₁≤k₁)(h₃:h₂≤k₂)
  (hp:0≤p₀)(hq:0≤q₀)
  (eh:h=p₀*h₁+q₀*h₂)(ek:k=p₀*k₁+q₀*k₂):h≤k:=by
 rw[eh,ek]
 exact add_le_add (mul_le_mul_of_nonneg_left h₀ hp) (mul_le_mul_of_nonneg_left h₃ hq)
include hs in
theorem aEp(a:ℚ):a=p₀*a+q₀*a:=by rw[←add_mul,hs,one_mul]
include hs hb he
theorem aEu(u:ℕ):
  aC5 b u s=p₀*aC5 l u s₁+q₀*aC5 v u s₂:=by
 unfold aC5
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(ajQ u:ℚ)^3*hs.symm
theorem aEv(u a w:ℕ):
  aC6 b u s a w=p₀*aC6 l u s₁ a w+q₀*aC6 v u s₂ a w:=by
 unfold aC6
 rw[hb,he]
 linear_combination 20*(ajQ u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm
theorem aFc(u:ℕ):
  aC6 b u s b u=p₀*aC6 l u s₁ l u+q₀*aC6 v u s₂ v u:=by
 unfold aC6
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(ajQ u:ℚ)^2*hs.symm
theorem aEt(u a w r t z:ℕ)(ε:ℚ):
  aC6 b u s (a+3) (w+3)+ε+z*aC6 b u s r t =
   p₀*(aC6 l u s₁ (a+3) (w+3)+ε+z*aC6 l u s₁ r t)+
   q₀*(aC6 v u s₂ (a+3) (w+3)+ε+z*aC6 v u s₂ r t):=by
 rw[aEv hs hb he,aEv hs hb he]
 linear_combination ε*hs.symm
end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
structure Gate(a w b u r t z n m:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ajQ u:ℚ)≤ s
 second:40*(b:ℚ)≤ s+40
 pos:0<aC5 b u s
 cap:aC6 b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ajQ u
 aEZ:117765*aC6 b u s (a+3) (w+3)*τ*(density f n+κ/2)≤ε^2*f
 valid:Valid (aC5 b u s) (aC6 b u s b u) (aC6 b u s r t)
  (aC6 b u s (a+3) (w+3)+ε+z*aC6 b u s r t) (density f n)
  a m (aDE a w b u r t z a) κ σ
namespace Gate
theorem aax(h₁:Gate a w l u r t z n m s₁ f κ ε τ σ)
  (h₂:Gate a w v u r t z n m s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  Gate a w b u r t z n m s f κ ε τ σ:=by
 have hh:=aEu hs hb he u
 have hk:=aFc hs hb he u
 have hm:=aEv hs hb he u (a+3) (w+3)
 have h₀:=aEr h₁.pos h₂.pos hp hq hs hh
 refine⟨aEq h₁.first h₂.first hp hq (aEp hs _) he,
  aEq h₁.second h₂.second hp hq ?_ ?_,h₀,
  aEq h₁.cap h₂.cap hp hq hk (aEp hs _),
  aEq h₁.horizontal h₂.horizontal hp hq (aEp hs _) ?_,h₁.vertical,
  aEq h₁.aEZ h₂.aEZ hp hq ?_ (aEp hs _),
  Valid.aax h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (aEv hs hb he ..) (aEt hs hb he ..) (aE0 hp hq hs hb ..)⟩
 · rw[hb];ring
 · rw[he];linarith only[hs]
 · rw[he];ring
 rw[hm];ring
variable(h:Gate a w b u r t z n m s f κ ε τ σ)
include h
theorem aEJ{j:ℕ}(hu:3≤u)(hb:b≤229)
  (hl:1≤l)(hl':l≤229)(he:l*s=j):
  ∃B:Box Coord,∃l,Gauge B b u l s:=by
 apply gauge hu (by omega) h.first _ hl (by omega) he
 rcases b with _|b
 · simp only[Nat.zero_sub,Nat.cast_zero,mul_zero]
   exact le_trans (by positivity) h.first
 have hh:=h.second
 rw[Nat.add_sub_cancel]
 push_cast at hh
 linarith only[hh]
theorem fit(hg:Gauge B b u l s)(ht:0≤τ)(hε:0<ε)(hf:0<f):
  aCM B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 have hκ:0≤κ:=le_trans (hg.aDD b u ▸ aC2 hg.toRoom l b u b u) h.cap
 have hd:0≤density f n+κ/2:=add_nonneg (mul_nonneg (div_nonneg (by norm_num) hf.le) (Nat.cast_nonneg n)) (by linarith only[hκ])
 have hc:=aC2 hg.toRoom l b u (a+3) (w+3)
 have hm:117765*charge B l b u (a+3) (w+3)*τ*(density f n+κ/2) ≤
   117765*charge B l b u (a+3) (w+3)*τ*(density f n+κ/2):=by
  have h0:0≤charge B l b u (a+3) (w+3)*τ*(density f n+κ/2):=mul_nonneg (mul_nonneg hc ht) hd
  linarith only[h0]
 have hm':117765*charge B l b u (a+3) (w+3)*τ*(density f n+κ/2)≤ε^2*f:=by
  rw[hg.aDD]
  exact h.aEZ
 refine le_trans ?_ (hm.trans hm')
 exact mul_le_mul_of_nonneg_left (min_le_left _ _)
  (mul_nonneg (mul_nonneg (by norm_num) hc) ht)
end Gate
end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
def aEj(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<ε∧0≤τ∧Gauge B b u l s∧Gate a w b u r t z n m s f κ ε τ σ
theorem bracket{s₁ s₂:ℕ}(hl:l≤b)(hv:b≤v)(hc:v≤229):
  ∃(p q:ℚ) (i j:ℕ),0≤p∧0≤q∧p+q=1∧(b:ℚ)=p*l+q*v ∧
   1≤ i∧i≤229∧i*(p*s₁+q*s₂)=(j:ℚ):=by
 rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
 · have h₀:(0:ℚ)<(v:ℚ)-l:=sub_pos.mpr (by exact_mod_cast ht)
   have h₁:(l:ℚ)≤b:=by exact_mod_cast hl
   have h₂:(b:ℚ)≤v:=by exact_mod_cast hv
   refine⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
    div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
    ?_,?_,by omega,by omega,?_⟩
   · field_simp
     ring
   · field_simp
     ring
   rw[Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
    Nat.cast_sub hl]
   field_simp
 have he:b=l:=by omega
 exact⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp[he],
  by decide,by decide,by simp⟩
theorem aEj.between{s₁ s₂:ℕ}
  (h₁:Gate a w l u r t z n v (s₁:ℚ) f κ ε τ σ)
  (h₂:Gate a w v u r t z n v (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤229)(hl:l≤b)(hv:b≤v):
  aEj a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=Gate.aax h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.aEJ hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,hv,hε,hτ,hg,hh⟩
theorem aE2(hu:3≤u)(hb:b≤229):
  ∃B:Box Coord,∃l,Gauge B b u l (ajL b u):=by
 have h₁:33*ajQ u≤ajL b u:=le_max_left ..
 have h₂:40*(b-1)≤ajL b u:=le_max_right ..
 exact gauge (l:=1) hu (by omega) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  Dp Dp (j:=ajL b u) (by simp)
end
end
end ce2.aeP
end
