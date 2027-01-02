import ProximityPrize.SubmissionLower.TiltRim7113
set_option Elab.async false
set_option linter.all false
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.adH.Tilt
open aaa.adI MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae abk.Geometry.anM
open scoped Classical Pointwise
variable{k ι:Type} [Field k]
 {a w m z p R y d n c C N L l:ℕ}
def hLa(k:Type)[Field k](a w z p R L d n:ℕ):=
 aG5 k (tiles a w z p R L) (fun x=>n-d*x.degree)
instance nyy:Module.Finite k (hLa k a w z p R L d n):=aHg
theorem hLd(hz:z≤l):
  hLa k a w z p R L d n≤adI.awu k a w l d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 obtain⟨hd,hw,h₃,_⟩:=afH.mp ha
 exact⟨adI.entry.mpr ⟨hd,hw,h₃.trans hz⟩,hb⟩
theorem hLb(α β:k)(a w z p R L m d n:ℕ):
  (hLa k a w z p R L d n).map (aFD α β m)≤targets α a w z p R L m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
theorem nyx[Fintype ι](pin msg:ι→k)(hz:z≤l)
  (a w p R L m d n:ℕ):
  volume a w z p R L d n≤Fintype.card ι*aav a w z p R L m +
   finrank k (aHu pin msg m a w l d n):=by
 rw[show volume a w z p R L d n=finrank k (hLa k a w z p R L d n)
  from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=hLa k a w z p R L d n)
  (W:=aHu pin msg m a w l d n) (fun i=>aFD (pin i) (msg i) m)
  (fun _ hF he=>aGp.mpr
   ⟨hLd hz hF,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (hLb ..)).trans (bgc ..)
theorem nwP(ha:w≤a)(hl:2*w≤L)(hn:d*a≤n)
  (hs:rectangle (vdJ a w z p R L d n) (w+1) 256=N):
  volume a w z p R L d n=N:=by
 rw[mass ha hl hn]
 rwa[gcE] at hs
theorem nyA(h:m+w≤a+2*z+4):
  Trim.fuX a w z m=0:=by
 have hv:Trim.arg w m a z=0:=by unfold Trim.arg;omega
 simp[Trim.fuX,hv,Trim.correction]
theorem nyz(h:m+w+y≤a+4*z):
  adH.bhu a w z y m=0:=by
 refine sum_eq_zero ?_
 rintro ⟨i,j,b,r⟩ ht
 rw[bhm] at ht
 change bgV (height a w i j m-r-4*(z-b))=0
 have h₁:height a w i j m-r-4*(z-b)=0:=by
  unfold height
  omega
 rw[h₁]
 decide
/-- The exact correction is needed because the fourth equation subtracts a bill. -/
theorem veZ(hg:nwM a w z p R y m)(hr:Rim a w z p R m)
  (ha:bgQ.allowed a w z p m=true)
  (hc:m+w≤a+p+1)(ht:m+w≤a+2*z+4)(hs:m+w+y≤a+4*z)
  (hp:gcx w z p R m=36*(C:ℤ))
  (hv:bgQ.value a w z p m=12*((c+C+bhh a w y m:ℕ):ℤ)):
  aav a w z p R (a+w-y) m=c:=by
 have h:=bgQ.kbi (bgQ.kbe ha)
 rw[nwA hc,nyA ht,hv,bhj] at h
 have h₁:=balance hr
 rw[reindex hr] at h₁
 rw[bky] at hp
 have h₂:=delta hr
 rw[flat,bgU hg,bht,nyz hs] at h₂
 omega
theorem kE0[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144)
  (hz:z≤l)(hb:aav a w z p R L m=c)(hv:volume a w z p R L d n=C)
  (hu:262144*c+N≤C):
  N≤finrank k (aHu pin msg m a w l d n):=by
 have h:=nyx pin msg hz a w p R L m d n
 rw[hi,hb,hv] at h
 omega
end aaa.adH.Tilt
end
end
section
namespace aaa.asd.aQA
variable{a b c s e f v E G V:ℕ}
def ve3(e f c v:ℕ):=
 min (f+min e f) (min (2*v) (v+min e c))
def j4o(a b s t:ℕ):=
 min (a+t) (min (s+t) (s+(b+t)/2))
private theorem ve7{i j k l:ℕ}(ha:i≤k)(hb:j≤l):
  min i j≤ min k l:=by omega
theorem ve6(h:e≤E)(a b c s:ℕ):
  aaK a b c s e≤aaK a b c s E:=by
 unfold aaK limit
 exact ve7 (ve7 (by omega) (by omega))
  (ve7 (ve7 (ve7 (by omega) (by omega)) (ve7 (by omega) (by omega)))
   (ve7 (by omega) (by omega)))
theorem ve8(h:e≤E)(a b s:ℕ):
  j4o a b s e≤j4o a b s E:=by
 unfold j4o
 exact ve7 (by omega) (ve7 (by omega) (by omega))
theorem ve9(a b s i j:ℕ):j4o a b s (min i j)=min (j4o a b s i) (j4o a b s j):=by
 rcases Nat.le_total i j with h|h
 · rw[Nat.min_eq_left h,Nat.min_eq_left (ve8 h a b s)]
 · rw[Nat.min_eq_right h,Nat.min_eq_right (ve8 h a b s)]
theorem ve2(a b c s e f v:ℕ):
  m0h a b c s e f v =
  min (aaK a b c s (min e f)) (j4o a b s (ve3 e f c v)):=by
 have h₁ (r:ℕ):min (min (a+f+r) (s+f+r)) ((2*s+b+f+r)/2) =
   j4o a b s (f+r):=by
  unfold j4o
  rw[Nat.min_assoc,Nat.add_assoc a,Nat.add_assoc s]
  rw[show(2*s+b+f+r)/2=s+(b+(f+r))/2 by omega]
 unfold m0h bhn ve3
 dsimp only
 rw[h₁,Nat.min_assoc,ve9]
 rfl
theorem ve4(he:e≤E)(hf:f≤G)(hv:v≤V)(ht:v+c≤2*e+1):
  ve3 e f c v=min (ve3 e G c v) (ve3 E f c V):=by
 unfold ve3
 omega
theorem nyw(he:e≤E)(hf:f≤G)(hv:v≤V)(ht:v+c≤2*e+1)(a b s:ℕ):
  m0h a b c s e f v=min (m0h a b c s e G v) (m0h a b c s E f V):=by
 rw[ve2,ve2,ve2]
 have h₁:aaK a b c s (min e f)=min (aaK a b c s (min e G)) (aaK a b c s (min E f)):=by
  have h₂:=ve6 (show min e f≤ min e G by omega) a b c s
  have h₃:=ve6 (show min e f≤ min E f by omega) a b c s
  rcases (show min e f=min e G∨min e f=min E f by omega) with h|h
  · rw[h] at h₃ ⊢
    exact(Nat.min_eq_left h₃).symm
  · rw[h] at h₂ ⊢
    exact(Nat.min_eq_right h₂).symm
 rw[h₁,ve4 he hf hv ht,ve9]
 omega
end aaa.asd.aQA
noncomputable section
namespace aaa.adH.Tilt.Mix
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
structure nwn where
 z:ℕ
 nxl:ℕ
 p:ℕ
 P:ℕ
 r:ℕ
 R:ℕ
 hz:z≤nxl
 hp:p≤P
 hr:r≤R
 hc:r≤2*z+1
def first(cutFrame:nwn)(c d:ℕ):=d≤cutFrame.z∧c+2*d≤cutFrame.r
def second(cutFrame:nwn)(c d:ℕ):=c+d≤cutFrame.p
def pass(cutFrame:nwn)(c d:ℕ):=
 d≤cutFrame.nxl∧c+d≤cutFrame.P∧c+2*d≤cutFrame.R∧(first cutFrame c d∨second cutFrame c d)
def fee(w:ℕ)(cutFrame:nwn)(m a b c d:ℕ):=
 let A:=asd.aQA.fee w cutFrame.z cutFrame.P cutFrame.r m a b c d
 let B:=asd.aQA.fee w cutFrame.nxl cutFrame.p cutFrame.R m a b c d
 if first cutFrame c d then if second cutFrame c d then min A B else A else B
variable{a b c d w m h i j l n p q r:ℕ}{cutFrame:nwn}
theorem nxk(hp:pass cutFrame c d)(w m a b:ℕ):
  ∃z p r,d≤z∧c+d≤p∧c+2*d≤r ∧
   fee w cutFrame m a b c d=asd.aQA.fee w z p r m a b c d ∧
   ∀c' d',d'≤z→c'+d'≤p→c'+2*d'≤r→pass cutFrame c' d':=by
 have ha:∀c' d',d'≤cutFrame.z→c'+d'≤cutFrame.P→c'+2*d'≤cutFrame.r→pass cutFrame c' d':=
  fun _ _ hd hc hr=>⟨Nat.le_trans hd cutFrame.hz,hc,Nat.le_trans hr cutFrame.hr,Or.inl ⟨hd,hr⟩⟩
 have hb:∀c' d',d'≤cutFrame.nxl→c'+d'≤cutFrame.p→c'+2*d'≤cutFrame.R→pass cutFrame c' d':=
  fun _ _ hd hc hr=>⟨hd,Nat.le_trans hc cutFrame.hp,hr,Or.inr hc⟩
 obtain⟨hd,hp,hr,h⟩:=hp
 by_cases hf:first cutFrame c d
 · by_cases hs:second cutFrame c d
   · rcases min_choice (asd.aQA.fee w cutFrame.z cutFrame.P cutFrame.r m a b c d)
       (asd.aQA.fee w cutFrame.nxl cutFrame.p cutFrame.R m a b c d) with he|he
     · exact⟨cutFrame.z,cutFrame.P,cutFrame.r,hf.1,hp,hf.2,by simp only[fee,ite_eq_left hf,ite_eq_left hs,he],ha⟩
     · exact⟨cutFrame.nxl,cutFrame.p,cutFrame.R,hd,hs,hr,by simp only[fee,ite_eq_left hf,ite_eq_left hs,he],hb⟩
   · exact⟨cutFrame.z,cutFrame.P,cutFrame.r,hf.1,hp,hf.2,by simp only[fee,ite_eq_left hf,ite_eq_right hs],ha⟩
 exact⟨cutFrame.nxl,cutFrame.p,cutFrame.R,hd,h.resolve_left hf,hr,by simp only[fee,ite_eq_right hf],hb⟩
theorem reduce{K R:Type*} [Field K][CommRing R][Algebra K R]
  {J:Jet R}{S:Submodule K R}(hp:J.Hit)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h a b c d,b+2*c+3*d≤w→pass cutFrame c d→h<fee w cutFrame m a b c d →
   J.raw h a b c d∈S)
  (hw:b+2*c+3*d≤w)(hc:pass cutFrame c d):J.raw h a b c d∈S:=by
 suffices ∀i j h a b c d,b+2*c+3*d≤w→pass cutFrame c d→w-(b+2*c+3*d)< i→w-(c+2*d)<j →
   J.raw h a b c d∈S from this (w+1) (w+1) _ _ _ _ _ hw hc (by omega) (by omega)
 intro i
 induction i with
 | zero=>intros;omega
 | succ i ih=>
  intro j
  induction j with
  | zero=>intros;omega
  | succ j jh=>
   intro h a b c d h₁ h₂ h₃ h₄
   by_cases hh:h<fee w cutFrame m a b c d
   · exact hs _ _ _ _ _ h₁ h₂ hh
   obtain⟨z,p,r,hd,hct,hcp,he,hn⟩:=nxk h₂ w m a b
   rw[he] at hh
   apply asd.aQA.exchange hp h₁ hd hct hcp (le_of_not_gt hh) hz
   intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2 hcp2
   have hu:=hn c' d' h₈ hct2 hcp2
   by_cases h₉:b+2*c+3*d=b'+2*c'+3*d'
   · exact jh _ _ _ _ _ h₆ hu (by omega) (by omega)
   exact ih (w+1) _ _ _ _ _ h₆ hu (by omega) (by omega)
def tiles(n w:ℕ)(cutFrame:nwn)(L:ℕ):=
 (Tilt.tiles n w cutFrame.nxl cutFrame.P cutFrame.R L).filter fun x=>first cutFrame (x 2) (x 3)∨second cutFrame (x 2) (x 3)
theorem afH{x:Shape}{L:ℕ}:x∈tiles n w cutFrame L↔
  x.degree≤n∧ord x≤w∧pass cutFrame (x 2) (x 3)∧x.degree+(x 1+x 2+x 3)≤L:=by
 rw[tiles,mem_filter,Tilt.afH,pass]
 tauto
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def charge(w:ℕ)(cutFrame:nwn)(L m:ℕ)(x:Shape):=
 let i:=offset L x.degree
 fee w cutFrame (m-i) (x 0-i) (x 1) (x 2) (x 3)
def aav(n w:ℕ)(cutFrame:nwn)(L m:ℕ):= ∑x∈tiles n w cutFrame L,charge w cutFrame L m x
def keys(n w:ℕ)(cutFrame:nwn)(L m:ℕ):=(tiles n w cutFrame L).sigma (fun x=>range (charge w cutFrame L m x))
theorem bfU(m:ℕ):(keys n w cutFrame L m).card=aav n w cutFrame L m:=by
 simp[keys,card_sigma,aav]
def targets(α:k)(n w:ℕ)(cutFrame:nwn)(L m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys n w cutFrame L m)=>col α m j.val.1 j.val.2)
instance bfM:Module.Finite k (targets α n w cutFrame L m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bgc(α:k)(m:ℕ):
  finrank k (targets α n w cutFrame L m)≤aav n w cutFrame L m:=by
 rw[targets,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bfT(hx:x∈tiles n w cutFrame L)(hi:i<charge w cutFrame L m x)(α:k):
  col α m x i∈targets α n w cutFrame L m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hc:pass cutFrame c d)(htop:a+b+c+d+(b+c+d)≤L):project α m ((aHr α).raw h a b c d)∈targets α n w cutFrame L m:=by
 let q:=a+b+c+d
 let i:=offset L q
 have hi:i≤a:=by
  unfold i offset q
  omega
 let J:=aHr α
 let U:=(targets α n w cutFrame L m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α n w cutFrame L m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[aGV]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (adO α).first _) hv
   change aGg α^m∣ _ at hh
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→pass cutFrame c d →
   h<fee w cutFrame (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α n w cutFrame L m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':i+a+b+c+d+(b+c+d)≤L:=by
       have hi':i=2*q-L:=rfl
       omega
      have hq:q≤n:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤n by omega,hw,hc,he'⟩
    rw[charge,adW]
    change h<fee w cutFrame (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
    rw[heq,show offset L q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=reduce (h:=h) (a:=a-i) (adO α) hz hs hw hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α n w cutFrame L m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hc:pass cutFrame c d)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α n w cutFrame L m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h m ha hw hc htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hc:pass cutFrame c d)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α n w cutFrame L m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 (L:=L) α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hc
  (by omega)
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem bfW(α β:k)(m:ℕ)(hx:x∈tiles n w cutFrame L)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α n w cutFrame L m:=by
 obtain⟨ha,hw,hc,htop⟩:=afH.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 rw[adW] at htop
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β m ha hw hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
/-- Pay the fourth cap and the slope on the same monomial. -/
def volume(a w:ℕ)(cutFrame:nwn)(L d n:ℕ):=
 ∑x∈tiles a w cutFrame L,(n-d*x.degree)
theorem aQ3(n w:ℕ)(cutFrame:nwn)(L:ℕ):
  Tilt.tiles n w cutFrame.z cutFrame.P cutFrame.r L =
  (Tilt.tiles n w cutFrame.nxl cutFrame.P cutFrame.R L).filter fun x=>first cutFrame (x 2) (x 3):=by
 ext x
 rw[Tilt.afH,mem_filter,Tilt.afH,first]
 have hz:=cutFrame.hz
 have hr:=cutFrame.hr
 omega
theorem aRm(n w:ℕ)(cutFrame:nwn)(L:ℕ):
  Tilt.tiles n w cutFrame.nxl cutFrame.p cutFrame.R L =
  (Tilt.tiles n w cutFrame.nxl cutFrame.P cutFrame.R L).filter fun x=>second cutFrame (x 2) (x 3):=by
 ext x
 rw[Tilt.afH,mem_filter,Tilt.afH,second]
 have hp:=cutFrame.hp
 omega
theorem ve5(n w:ℕ)(cutFrame:nwn)(L:ℕ):
  Tilt.tiles n w cutFrame.z cutFrame.p cutFrame.r L =
  (Tilt.tiles n w cutFrame.nxl cutFrame.P cutFrame.R L).filter fun x=>first cutFrame (x 2) (x 3)∧second cutFrame (x 2) (x 3):=by
 ext x
 rw[Tilt.afH,mem_filter,Tilt.afH,first,second]
 have hz:=cutFrame.hz
 have hr:=cutFrame.hr
 have hp:=cutFrame.hp
 omega
theorem ve0{x:Shape}(hf:first cutFrame (x 2) (x 3))(hs:second cutFrame (x 2) (x 3))
  (w L m:ℕ):
  charge w cutFrame L m x+Tilt.charge w cutFrame.z cutFrame.p cutFrame.r L m x =
   Tilt.charge w cutFrame.z cutFrame.P cutFrame.r L m x+Tilt.charge w cutFrame.nxl cutFrame.p cutFrame.R L m x:=by
 have hz:=cutFrame.hz
 have hp:=cutFrame.hp
 have hr:=cutFrame.hr
 have hc:=cutFrame.hc
 have hd:=hf.1
 have hb:=hf.2
 have he:=asd.aQA.nyw
  (by omega:cutFrame.z-x 3≤cutFrame.nxl-x 3)
  (by omega:cutFrame.p-(x 2+x 3)≤cutFrame.P-(x 2+x 3))
  (by omega:cutFrame.r-(x 2+2*x 3)≤cutFrame.R-(x 2+2*x 3))
  (by omega:cutFrame.r-(x 2+2*x 3)+x 2≤2*(cutFrame.z-x 3)+1)
  (x 0-offset L x.degree) (x 1) (w-(x 1+2*x 2+3*x 3))
 simp only[charge,fee,ite_eq_left hf,ite_eq_left hs,Tilt.charge,asd.aQA.fee,asd.aQA.auT,he]
 omega
theorem ve1(n w:ℕ)(cutFrame:nwn)(L m:ℕ):
  aav n w cutFrame L m+Tilt.aav n w cutFrame.z cutFrame.p cutFrame.r L m =
   Tilt.aav n w cutFrame.z cutFrame.P cutFrame.r L m+Tilt.aav n w cutFrame.nxl cutFrame.p cutFrame.R L m:=by
 unfold aav Tilt.aav
 rw[tiles,aQ3 n w cutFrame L,aRm n w cutFrame L,ve5 n w cutFrame L]
 simp only[sum_filter,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 by_cases hf:first cutFrame (x 2) (x 3)
 · by_cases hs:second cutFrame (x 2) (x 3)
   · simpa only[hf,hs,true_or,true_and,if_true] using ve0 hf hs w L m
   · simp[hf,hs,charge,fee,Tilt.charge]
 · by_cases hs:second cutFrame (x 2) (x 3)
   · simp[hf,hs,charge,fee,Tilt.charge]
   · simp[hf,hs]
theorem vfa(n w:ℕ)(cutFrame:nwn)(L d H:ℕ):
  volume n w cutFrame L d H+Tilt.volume n w cutFrame.z cutFrame.p cutFrame.r L d H =
   Tilt.volume n w cutFrame.z cutFrame.P cutFrame.r L d H+Tilt.volume n w cutFrame.nxl cutFrame.p cutFrame.R L d H:=by
 unfold volume Tilt.volume
 rw[tiles,aQ3 n w cutFrame L,aRm n w cutFrame L,ve5 n w cutFrame L]
 simp only[sum_filter,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 by_cases hf:first cutFrame (x 2) (x 3)<;>by_cases hs:second cutFrame (x 2) (x 3)<;>simp[hf,hs]
theorem nxj{a b c d e:ℕ}(h:a+b=c+d)(he:c+d=e+b):a=e:=
 Nat.add_right_cancel (h.trans he)
variable{ι:Type}{C N:ℕ}
def hLa(k:Type)[Field k](a w:ℕ)(cutFrame:nwn)(L d n:ℕ):=
 aG5 k (tiles a w cutFrame L) (fun x=>n-d*x.degree)
instance nyy:Module.Finite k (hLa k a w cutFrame L d n):=aHg
theorem hLd(hz:cutFrame.nxl≤l):
  hLa k a w cutFrame L d n≤adI.awu k a w l d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 obtain⟨hd,hw,h₃,_⟩:=afH.mp ha
 exact⟨adI.entry.mpr ⟨hd,hw,h₃.1.trans hz⟩,hb⟩
theorem hLb(α β:k)(a w:ℕ)(cutFrame:nwn)(L m d n:ℕ):
  (hLa k a w cutFrame L d n).map (aFD α β m)≤targets α a w cutFrame L m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
theorem nyx[Fintype ι](pin msg:ι→k)(hz:cutFrame.nxl≤l)
  (a w L m d n:ℕ):
  volume a w cutFrame L d n≤Fintype.card ι*aav a w cutFrame L m +
   finrank k (aHu pin msg m a w l d n):=by
 rw[show volume a w cutFrame L d n=finrank k (hLa k a w cutFrame L d n)
  from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=hLa k a w cutFrame L d n)
  (W:=aHu pin msg m a w l d n) (fun i=>aFD (pin i) (msg i) m)
  (fun _ hF he=>aGp.mpr
   ⟨hLd hz hF,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (hLb ..)).trans (bgc ..)
theorem kE0[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144)
  (hz:cutFrame.nxl≤l)(hb:aav a w cutFrame L m=c)(hv:volume a w cutFrame L d n=C)
  (hu:262144*c+N≤C):
  N≤finrank k (aHu pin msg m a w l d n):=by
 have h:=nyx pin msg hz a w L m d n
 rw[hi,hb,hv] at h
 omega
end aaa.adH.Tilt.Mix
end
end
section
noncomputable section
namespace aaa.adH.Tilt.Mix
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def kEZ:nwn:=⟨26,30,46,49,52,61,by decide,by decide,by decide,by decide⟩
theorem vfP:Tilt.volume 251 109 26 49 52 314 131961 (186*178276-0)=96881170960452:=
 nwP Dp Dp Dp Kq
theorem vfQ:Tilt.volume 251 109 30 46 61 314 131961 (186*178276-0)=103808376789012:=
 nwP Dp Dp Dp Kq
theorem vfR:Tilt.volume 251 109 26 46 52 314 131961 (186*178276-0)=96406462543296:=
 nwP Dp Dp Dp Kq
theorem kEY:volume 251 109 kEZ 314 131961 (186*178276-0)=104283085206168:=by
 have h:=vfa 251 109 kEZ 314 131961 (186*178276-0)
 rw[show kEZ.z=26 from rfl,show kEZ.nxl=30 from rfl,
  show kEZ.p=46 from rfl,show kEZ.P=49 from rfl,
  show kEZ.r=52 from rfl,show kEZ.R=61 from rfl,
  vfP,vfQ,vfR] at h
 exact nxj h Kq
theorem vfM:Tilt.aav 251 109 26 49 52 314 186=369612185:=by
 have hg:nwM 251 109 26 49 52 46 186:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 251 109 26 49 52 186:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=369612185) (C:=26936806) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 251+109-46=314 from rfl] at hbill
 exact hbill
theorem vfN:Tilt.aav 251 109 30 46 61 314 186=395770736:=by
 have hg:nwM 251 109 30 46 61 46 186:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 251 109 30 46 61 186:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=395770736) (C:=4967606) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 251+109-46=314 from rfl] at hbill
 exact hbill
theorem vfO:Tilt.aav 251 109 26 46 52 314 186=367816583:=by
 have hg:nwM 251 109 26 46 52 46 186:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 251 109 26 46 52 186:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=367816583) (C:=25535925) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 251+109-46=314 from rfl] at hbill
 exact hbill
theorem kEX:aav 251 109 kEZ 314 186=397566338:=by
 have h:=ve1 251 109 kEZ 314 186
 rw[show kEZ.z=26 from rfl,show kEZ.nxl=30 from rfl,
  show kEZ.p=46 from rfl,show kEZ.P=49 from rfl,
  show kEZ.r=52 from rfl,show kEZ.R=61 from rfl,
  vfM,vfN,vfO] at h
 exact nxj h Kq
def hK3:nwn:=⟨21,24,36,39,42,49,by decide,by decide,by decide,by decide⟩
theorem vfx:Tilt.volume 198 87 21 39 42 249 131961 (147*178276-0)=31665812698806:=
 nwP Dp Dp Dp Kq
theorem vfy:Tilt.volume 198 87 24 36 49 249 131961 (147*178276-0)=33562063390872:=
 nwP Dp Dp Dp Kq
theorem vfz:Tilt.volume 198 87 21 36 42 249 131961 (147*178276-0)=31418321281521:=
 nwP Dp Dp Dp Kq
theorem hKU:volume 198 87 hK3 249 131961 (147*178276-0)=33809554808157:=by
 have h:=vfa 198 87 hK3 249 131961 (147*178276-0)
 rw[show hK3.z=21 from rfl,show hK3.nxl=24 from rfl,
  show hK3.p=36 from rfl,show hK3.P=39 from rfl,
  show hK3.r=42 from rfl,show hK3.R=49 from rfl,
  vfx,vfy,vfz] at h
 exact nxj h Kq
theorem vfu:Tilt.aav 198 87 21 39 42 249 147=121007357:=by
 have hg:nwM 198 87 21 39 42 36 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 198 87 21 39 42 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=121007357) (C:=7952705) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 198+87-36=249 from rfl] at hbill
 exact hbill
theorem vfv:Tilt.aav 198 87 24 36 49 249 147=128181475:=by
 have hg:nwM 198 87 24 36 49 36 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 198 87 24 36 49 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=128181475) (C:=1416453) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 198+87-36=249 from rfl] at hbill
 exact hbill
theorem vfw:Tilt.aav 198 87 21 36 42 249 147=120071440:=by
 have hg:nwM 198 87 21 36 42 36 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 198 87 21 36 42 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=120071440) (C:=7403474) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 198+87-36=249 from rfl] at hbill
 exact hbill
theorem hKS:aav 198 87 hK3 249 147=129117392:=by
 have h:=ve1 198 87 hK3 249 147
 rw[show hK3.z=21 from rfl,show hK3.nxl=24 from rfl,
  show hK3.p=36 from rfl,show hK3.P=39 from rfl,
  show hK3.r=42 from rfl,show hK3.R=49 from rfl,
  vfu,vfv,vfw] at h
 exact nxj h Kq
def hK4:nwn:=⟨20,23,35,38,40,47,by decide,by decide,by decide,by decide⟩
theorem vfJ:Tilt.volume 197 84 20 38 40 247 131961 (147*178276-131961)=28502331525645:=
 nwP Dp Dp Dp Kq
theorem vfK:Tilt.volume 197 84 23 35 47 247 131961 (147*178276-131961)=30456116337315:=
 nwP Dp Dp Dp Kq
theorem vfL:Tilt.volume 197 84 20 35 40 247 131961 (147*178276-131961)=28312374227964:=
 nwP Dp Dp Dp Kq
theorem hKY:volume 197 84 hK4 247 131961 (147*178276-131961)=30646073634996:=by
 have h:=vfa 197 84 hK4 247 131961 (147*178276-131961)
 rw[show hK4.z=20 from rfl,show hK4.nxl=23 from rfl,
  show hK4.p=35 from rfl,show hK4.P=38 from rfl,
  show hK4.r=40 from rfl,show hK4.R=47 from rfl,
  vfJ,vfK,vfL] at h
 exact nxj h Kq
theorem vfG:Tilt.aav 197 84 20 38 40 247 147=110275454:=by
 have hg:nwM 197 84 20 38 40 34 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 38 40 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=110275454) (C:=8053745) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem vfH:Tilt.aav 197 84 23 35 47 247 147=117763182:=by
 have hg:nwM 197 84 23 35 47 34 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 23 35 47 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=117763182) (C:=1433879) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem vfI:Tilt.aav 197 84 20 35 40 247 147=109547381:=by
 have hg:nwM 197 84 20 35 40 34 147:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 35 40 147:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=109547381) (C:=7498364) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem hKX:aav 197 84 hK4 247 147=118491255:=by
 have h:=ve1 197 84 hK4 247 147
 rw[show hK4.z=20 from rfl,show hK4.nxl=23 from rfl,
  show hK4.p=35 from rfl,show hK4.P=38 from rfl,
  show hK4.r=40 from rfl,show hK4.R=47 from rfl,
  vfG,vfH,vfI] at h
 exact nxj h Kq
theorem vfD:Tilt.aav 197 84 20 38 40 247 143=103121953:=by
 have hg:nwM 197 84 20 38 40 34 143:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 38 40 143:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=103121953) (C:=7527315) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem vfE:Tilt.aav 197 84 23 35 47 247 143=110120955:=by
 have hg:nwM 197 84 23 35 47 34 143:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 23 35 47 143:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=110120955) (C:=1342099) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem vfF:Tilt.aav 197 84 20 35 40 247 143=102442666:=by
 have hg:nwM 197 84 20 35 40 34 143:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 35 40 143:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=102442666) (C:=7008184) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem hKW:aav 197 84 hK4 247 143=110800242:=by
 have h:=ve1 197 84 hK4 247 143
 rw[show hK4.z=20 from rfl,show hK4.nxl=23 from rfl,
  show hK4.p=35 from rfl,show hK4.P=38 from rfl,
  show hK4.r=40 from rfl,show hK4.R=47 from rfl,
  vfD,vfE,vfF] at h
 exact nxj h Kq
theorem vfA:Tilt.aav 197 84 20 38 40 247 142=101374147:=by
 have hg:nwM 197 84 20 38 40 34 142:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 38 40 142:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=101374147) (C:=7398675) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem vfB:Tilt.aav 197 84 23 35 47 247 142=108253685:=by
 have hg:nwM 197 84 23 35 47 34 142:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 23 35 47 142:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=108253685) (C:=1319659) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem vfC:Tilt.aav 197 84 20 35 40 247 142=100706764:=by
 have hg:nwM 197 84 20 35 40 34 142:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 197 84 20 35 40 142:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=100706764) (C:=6888394) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 197+84-34=247 from rfl] at hbill
 exact hbill
theorem hKV:aav 197 84 hK4 247 142=108921068:=by
 have h:=ve1 197 84 hK4 247 142
 rw[show hK4.z=20 from rfl,show hK4.nxl=23 from rfl,
  show hK4.p=35 from rfl,show hK4.P=38 from rfl,
  show hK4.r=40 from rfl,show hK4.R=47 from rfl,
  vfA,vfB,vfC] at h
 exact nxj h Kq
end aaa.adH.Tilt.Mix
end
end
section
noncomputable section
namespace aaa.adH.Tilt.nwk
open aaa.adI abk.Geometry.anM MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
def nxh(z p r c d:ℕ):=d≤z∧c+d≤p∧c+2*d≤r
structure nwn where
 nxl:ℕ
 p:ℕ
 R:ℕ
 aN9:R≤2*nxl+1
 gx5:ℕ→ℕ→ Prop
 ask:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→ℕ
 outer:∀c d,gx5 c d→d≤nxl∧c+2*d≤R
 inner:∀c d,nxh nxl p R c d→ gx5 c d
 bound:∀w m a b c d,nxh nxl p R c d→ask w m a b c d≤asd.aQA.fee w nxl p R m a b c d
 pick:∀w m a b c d,gx5 c d →
  ∃z P r,z≤nxl∧p≤P∧r≤R∧r≤2*z+1∧nxh z P r c d ∧
   ask w m a b c d=asd.aQA.fee w z P r m a b c d ∧
   ∀c' d',nxh z P r c' d'→ gx5 c' d'
def base(z p r:ℕ)(hr:r≤2*z+1):nwn where
 nxl:=z
 p:=p
 R:=r
 aN9:=hr
 gx5:=nxh z p r
 ask:=fun w m a b c d=>asd.aQA.fee w z p r m a b c d
 outer:=fun _ _ h=>⟨h.1,h.2.2⟩
 inner:=fun _ _ h=>h
 bound:=fun _ _ _ _ _ _ _=>Nat.le_refl _
 pick:=fun _ _ _ _ _ _ h=>
  ⟨z,p,r,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hr,h,rfl,fun _ _ h'=>h'⟩
def plus(cutFrame:nwn)(z p r:ℕ)(hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)(hn:r≤2*z+1):nwn where
 nxl:=z
 p:=p
 R:=r
 aN9:=hn
 gx5:=fun c d=>cutFrame.gx5 c d∨nxh z p r c d
 ask:=fun w m a b c d=>
  let u:=cutFrame.ask w m a b c d
  let v:=asd.aQA.fee w z p r m a b c d
  if cutFrame.gx5 c d then if nxh z p r c d then min u v else u else v
 outer:=by
  intro c d h
  rcases h with he|he
  · have hh:=cutFrame.outer c d he
    exact⟨Nat.le_trans hh.1 hz,Nat.le_trans hh.2 hr⟩
  exact⟨he.1,he.2.2⟩
 inner:=fun _ _ h=>Or.inr h
 bound:=by
  intro w m a b c d h
  by_cases he:cutFrame.gx5 c d
  · simp only[ite_eq_left he,ite_eq_left h]
    omega
  simp only[ite_eq_right he]
  exact Nat.le_refl _
 pick:=by
  intro w m a b c d h
  by_cases he:cutFrame.gx5 c d
  · obtain⟨z',p',r',hz',hp',hr',hn',hb',eq',hi'⟩:=cutFrame.pick w m a b c d he
    by_cases hv:nxh z p r c d
    · rcases Nat.le_total (cutFrame.ask w m a b c d) (asd.aQA.fee w z p r m a b c d) with hle|hle
      · refine⟨z',p',r',Nat.le_trans hz' hz,Nat.le_trans hp hp',Nat.le_trans hr' hr,hn',hb',?_,
         fun i j h'=>Or.inl (hi' i j h')⟩
        simp only[ite_eq_left he,ite_eq_left hv,Nat.min_eq_left hle]
        exact eq'
      · refine⟨z,p,r,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hn,hv,?_,fun _ _ h'=>Or.inr h'⟩
        simp only[ite_eq_left he,ite_eq_left hv,Nat.min_eq_right hle]
    · refine⟨z',p',r',Nat.le_trans hz' hz,Nat.le_trans hp hp',Nat.le_trans hr' hr,hn',hb',?_,
       fun i j h'=>Or.inl (hi' i j h')⟩
      simp only[ite_eq_left he,ite_eq_right hv,eq']
  refine⟨z,p,r,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hn,h.resolve_left he,?_,fun _ _ h'=>Or.inr h'⟩
  simp only[ite_eq_right he]
variable{a b c d w m h i j l n p q r z:ℕ}{cutFrame:nwn}
theorem nyB {nxl P R : ℕ} (h : nxh z p r c d) (hz : z ≤ nxl) (hp : p ≤ P) (hr : r ≤ R) (hn : r ≤ 2*z+1)
    (w m a b : ℕ) :
    asd.aQA.fee w z p r m a b c d =
      max (asd.aQA.fee w z P r m a b c d) (asd.aQA.fee w nxl p R m a b c d) := by
  unfold nxh at h
  have he := asd.aQA.nyw
    (by omega : z-d ≤ nxl-d) (by omega : p-(c+d) ≤ P-(c+d))
    (by omega : r-(c+2*d) ≤ R-(c+2*d)) (by omega : r-(c+2*d)+c ≤ 2*(z-d)+1)
    a b (w-(b+2*c+3*d))
  unfold asd.aQA.fee asd.aQA.auT
  rw [he]
  omega
theorem nyC(h:nxh cutFrame.nxl p cutFrame.R c d)(hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)
  (w m a b:ℕ):
  asd.aQA.fee w cutFrame.nxl p cutFrame.R m a b c d =
   max (cutFrame.ask w m a b c d) (asd.aQA.fee w z p r m a b c d):=by
 have h₀:nxh cutFrame.nxl cutFrame.p cutFrame.R c d:=⟨h.1,Nat.le_trans h.2.1 hp,h.2.2⟩
 have h₁:=cutFrame.bound w m a b c d h₀
 have h₂:=nyB h hz hp hr cutFrame.aN9 w m a b
 obtain⟨z',p',r',hz',hp',hr',hn',hb',eq',hi'⟩:=cutFrame.pick w m a b c d (cutFrame.inner c d h₀)
 have h₃:nxh z' p r' c d:=⟨hb'.1,h.2.1,hb'.2.2⟩
 have h₄:=nyB h₃ (Nat.le_trans hz' hz) (Nat.le_trans hp hp') (Nat.le_trans hr' hr) hn' w m a b
 have h₅:=nyB h₃ hz' (Nat.le_refl p) hr' hn' w m a b
 omega
def pass(cutFrame:nwn)(c d:ℕ):=cutFrame.gx5 c d
def fee(w:ℕ)(cutFrame:nwn)(m a b c d:ℕ):=cutFrame.ask w m a b c d
theorem nxk(hp:pass cutFrame c d)(w m a b:ℕ):
  ∃z p r,d≤z∧c+d≤p∧c+2*d≤r ∧
   fee w cutFrame m a b c d=asd.aQA.fee w z p r m a b c d ∧
   ∀c' d',d'≤z→c'+d'≤p→c'+2*d'≤r→pass cutFrame c' d':=by
 obtain⟨z,p,r,_,_,_,_,hh,he,hi⟩:=cutFrame.pick w m a b c d hp
 exact⟨z,p,r,hh.1,hh.2.1,hh.2.2,he,fun i j h₁ h₂ h₃=>hi i j ⟨h₁,h₂,h₃⟩⟩
theorem reduce{K R:Type*} [Field K][CommRing R][Algebra K R]
  {J:Jet R}{S:Submodule K R}(hp:J.Hit)
  (hz:∀v,J.t^m∣v→v∈S)
  (hs:∀h a b c d,b+2*c+3*d≤w→pass cutFrame c d→h<fee w cutFrame m a b c d →
   J.raw h a b c d∈S)
  (hw:b+2*c+3*d≤w)(hc:pass cutFrame c d):J.raw h a b c d∈S:=by
 suffices ∀i j h a b c d,b+2*c+3*d≤w→pass cutFrame c d→w-(b+2*c+3*d)< i→w-(c+2*d)<j →
   J.raw h a b c d∈S from this (w+1) (w+1) _ _ _ _ _ hw hc (by omega) (by omega)
 intro i
 induction i with
 | zero=>intros;omega
 | succ i ih=>
  intro j
  induction j with
  | zero=>intros;omega
  | succ j jh=>
   intro h a b c d h₁ h₂ h₃ h₄
   by_cases hh:h<fee w cutFrame m a b c d
   · exact hs _ _ _ _ _ h₁ h₂ hh
   obtain⟨z,p,r,hd,hct,hcp,he,hn⟩:=nxk h₂ w m a b
   rw[he] at hh
   apply asd.aQA.exchange hp h₁ hd hct hcp (le_of_not_gt hh) hz
   intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2 hcp2
   have hu:=hn c' d' h₈ hct2 hcp2
   by_cases h₉:b+2*c+3*d=b'+2*c'+3*d'
   · exact jh _ _ _ _ _ h₆ hu (by omega) (by omega)
   exact ih (w+1) _ _ _ _ _ h₆ hu (by omega) (by omega)
def tiles(n w:ℕ)(cutFrame:nwn)(L:ℕ):=
 (adH.tiles n w w w L).filter fun x=>pass cutFrame (x 2) (x 3)
theorem afH{x:Shape}{L:ℕ}:x∈tiles n w cutFrame L↔
  x.degree≤n∧ord x≤w∧pass cutFrame (x 2) (x 3)∧x.degree+(x 1+x 2+x 3)≤L:=by
 rw[tiles,mem_filter,adH.afH,ad8]
 constructor
 · rintro ⟨⟨ha,hw,_,_,hl⟩,hp⟩
   exact⟨ha,hw,hp,hl⟩
 · rintro ⟨ha,hw,hp,hl⟩
   exact⟨⟨ha,hw,by omega,by omega,hl⟩,hp⟩
theorem nxi(n w z p r L:ℕ):
  Tilt.tiles n w z p r L =
  (adH.tiles n w w w L).filter fun x=>nxh z p r (x 2) (x 3):=by
 ext x
 rw[Tilt.afH,mem_filter,adH.afH,nxh,ad8]
 omega
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{L:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def charge(w:ℕ)(cutFrame:nwn)(L m:ℕ)(x:Shape):=
 let i:=offset L x.degree
 fee w cutFrame (m-i) (x 0-i) (x 1) (x 2) (x 3)
def aav(n w:ℕ)(cutFrame:nwn)(L m:ℕ):= ∑x∈tiles n w cutFrame L,charge w cutFrame L m x
def keys(n w:ℕ)(cutFrame:nwn)(L m:ℕ):=(tiles n w cutFrame L).sigma (fun x=>range (charge w cutFrame L m x))
theorem bfU(m:ℕ):(keys n w cutFrame L m).card=aav n w cutFrame L m:=by
 simp[keys,card_sigma,aav]
def targets(α:k)(n w:ℕ)(cutFrame:nwn)(L m:ℕ):Submodule k (Image α m):=
 Submodule.span k (Set.range fun j: ↥(keys n w cutFrame L m)=>col α m j.val.1 j.val.2)
instance bfM:Module.Finite k (targets α n w cutFrame L m):=
 Module.Finite.span_of_finite _ (Set.finite_range _)
theorem bgc(α:k)(m:ℕ):
  finrank k (targets α n w cutFrame L m)≤aav n w cutFrame L m:=by
 rw[targets,←bfU,←Fintype.card_coe]
 refine(finrank_span_le_card _).trans ?_
 rw[Set.toFinset_card]
 exact Fintype.card_range_le _
theorem bfT(hx:x∈tiles n w cutFrame L)(hi:i<charge w cutFrame L m x)(α:k):
  col α m x i∈targets α n w cutFrame L m:=
 Submodule.subset_span (Set.mem_range.mpr
  ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)
theorem bf6(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hc:pass cutFrame c d)(htop:a+b+c+d+(b+c+d)≤L):project α m ((aHr α).raw h a b c d)∈targets α n w cutFrame L m:=by
 let q:=a+b+c+d
 let i:=offset L q
 have hi:i≤a:=by
  unfold i offset q
  omega
 let J:=aHr α
 let U:=(targets α n w cutFrame L m).comap (project α m)
 let V:=U.comap ((homogeneousComponent q).restrictScalars k)
 let coveredSubspace:=V.comap (LinearMap.mulLeft k (J.u^i))
 have raw (h a b c d:ℕ):J.u^i*J.raw h a b c d=J.raw h (i+a) b c d:=by
  simp only[Jet.raw,pow_add]
  ring
 have hz:∀v,J.t^(m-i)∣v→v∈coveredSubspace:=by
  intro v hv
  change project α m (homogeneousComponent q (J.u^i*v))∈targets α n w cutFrame L m
  have hh:project α m (homogeneousComponent q (J.u^i*v))=0:=by
   rw[aGV]
   have hh:J.t^m∣J.u^i*v:=by
    refine(pow_dvd_pow _ (show m≤ i+(m-i) by omega)).trans ?_
    rw[pow_add]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (adO α).first _) hv
   change aGg α^m∣ _ at hh
   rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
   intro x
   rw[coeff_homogeneousComponent]
   split
   · exact hh x
   exact dvd_zero _
  rw[hh]
  exact Submodule.zero_mem _
 have hs:∀h a b c d,b+2*c+3*d≤w→pass cutFrame c d →
   h<fee w cutFrame (m-i) a b c d →
   J.raw h a b c d∈coveredSubspace:=by
  intro h a b c d hw hc hh
  change project α m (homogeneousComponent q (J.u^i*J.raw h a b c d))∈targets α n w cutFrame L m
  rw[raw,homogeneousComponent_of_mem (aGX ..)]
  split
  · rename_i he
    have heq:i+a+b+c+d=q:=by omega
    refine bfT (x:=vec (i+a) b c d) (afH.mpr ?_) ?_ α
    · have he':i+a+b+c+d+(b+c+d)≤L:=by
       have hi':i=2*q-L:=rfl
       omega
      have hq:q≤n:=ha
      rw[adW,ad8]
      exact⟨show i+a+b+c+d≤n by omega,hw,hc,he'⟩
    rw[charge,adW]
    change h<fee w cutFrame (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
    rw[heq,show offset L q=i by rfl,Nat.add_sub_cancel_left]
    exact hh
  rw[map_zero]
  exact Submodule.zero_mem _
 have hh:=reduce (h:=h) (a:=a-i) (adO α) hz hs hw hc
 change project α m (homogeneousComponent q (J.u^i*J.raw h (a-i) b c d))∈targets α n w cutFrame L m at hh
 rw[raw,Nat.add_sub_of_le hi] at hh
 rwa[homogeneousComponent_eq_self (aGX ..)] at hh
theorem bf7(α:k)(h m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hc:pass cutFrame c d)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(aHr α).raw h a b c d)∈targets α n w cutFrame L m:=by
 induction P using Polynomial.induction_on generalizing h with
 | C x=>
  rw[←aGd,map_smul]
  exact Submodule.smul_mem _ _ (bf6 α h m ha hw hc htop)
 | add P Q ih ih'=>
  rw[map_add,add_mul,map_add]
  exact Submodule.add_mem _ (ih h) (ih' h)
 | monomial i x ih=>
  rw[pow_succ,←mul_assoc,map_mul cc]
  have he (Q:ahI k):Q*cc Polynomial.X*(aHr α).raw h a b c d =
    Q*(aHr α).raw (h+1) a b c d+α•(Q*(aHr α).raw h a b c d):=by
   rw[aG0,aGd,aGg,aGn,map_sub]
   ring
  rw[he,map_add,map_smul]
  exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))
theorem bf8(α β:k)(m:ℕ)(ha:a+b+c+d≤n)(hw:b+2*c+3*d≤w)
  (hc:pass cutFrame c d)(htop:a+b+c+d+(b+c+d)≤L)(P:Polynomial k):
  project α m (cc P*(cc (Polynomial.C β)+aGe α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
   targets α n w cutFrame L m:=by
 rw[add_comm _ (aGe α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hi':i≤a:=Nat.le_of_lt_succ (mem_range.mp hi)
 have ht:=bf7 (L:=L) α 0 m (a:=i) (by omega:i+b+c+d≤n) hw hc
  (by omega)
  (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
 rw[map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
 simp only[aHr,Jet.raw,pow_zero,one_mul] at ht
 convert ht using 2
 ring
theorem bfW(α β:k)(m:ℕ)(hx:x∈tiles n w cutFrame L)(P:Polynomial k):
  aFD α β m (monomial x P)∈targets α n w cutFrame L m:=by
 obtain⟨ha,hw,hc,htop⟩:=afH.mp hx
 rw[adW] at ha
 rw[ad8] at hw
 rw[adW] at htop
 change project α m (aHn α β (monomial x P))∈_
 rw[aGq]
 simp only[map_mul (aHn α β),map_pow (aHn α β),aHo,aHp,Matrix.cons_val]
 have ht:=bf8 α β m ha hw hc htop (P*2^(x 2)*6^(x 3))
 rw[map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
 change project α m (cc P*(cc (Polynomial.C β)+aGe α)^(x 0)*xx 0^(x 1) *
  (-2*xx 1)^(x 2)*(6*xx 2)^(x 3))∈_
 rw[show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
 convert ht using 2
 ring
/-- Pay the fourth cap and the slope on the same monomial. -/
def volume(a w:ℕ)(cutFrame:nwn)(L d n:ℕ):=
 ∑x∈tiles a w cutFrame L,(n-d*x.degree)
theorem nwo(n w z p r L m:ℕ)(hr:r≤2*z+1):
  aav n w (base z p r hr) L m=Tilt.aav n w z p r L m:=by
 rw[aav,Tilt.aav,tiles,nxi]<;>rfl
theorem nyk(n w z p r L d H:ℕ)(hr:r≤2*z+1):
  volume n w (base z p r hr) L d H=Tilt.volume n w z p r L d H:=by
 rw[volume,Tilt.volume,tiles,nxi]<;>rfl
theorem nxe(hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)(c d:ℕ):
  nxh cutFrame.nxl p cutFrame.R c d↔cutFrame.gx5 c d∧nxh z p r c d:=by
 constructor
 · intro hh
   exact⟨cutFrame.inner _ _ ⟨hh.1,hh.2.1.trans hp,hh.2.2⟩,hh.1.trans hz,hh.2.1,hh.2.2.trans hr⟩
 · rintro ⟨he,hv⟩
   have hh:=cutFrame.outer c d he
   exact⟨hh.1,hv.2.1,hh.2⟩
theorem nyv(n w L m:ℕ)(cutFrame:nwn)(z p r:ℕ)
  (hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)(hn:r≤2*z+1):
  aav n w (plus cutFrame z p r hz hp hr hn) L m+Tilt.aav n w cutFrame.nxl p cutFrame.R L m =
   aav n w cutFrame L m+Tilt.aav n w z p r L m:=by
 unfold aav Tilt.aav
 simp only[tiles,nxi,sum_filter,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 by_cases he:cutFrame.gx5 (x 2) (x 3)
 · by_cases hv:nxh z p r (x 2) (x 3)
   · have hh:=(nxe hz hp hr (x 2) (x 3)).mpr ⟨he,hv⟩
     have hx:=nyC hh hz hp hr w (m-offset L x.degree) (x 0-offset L x.degree) (x 1)
     simp only[pass,plus,he,hv,hh,true_or,ite_true,charge,fee,Tilt.charge,hx]
     omega
   · simp[pass,plus,charge,fee,he,hv,nxe hz hp hr]
 · by_cases hv:nxh z p r (x 2) (x 3)
   · simp[pass,plus,charge,fee,Tilt.charge,he,hv,nxe hz hp hr]
   · simp[pass,plus,he,hv,nxe hz hp hr]
theorem nyE(n w L d H:ℕ)(cutFrame:nwn)(z p r:ℕ)
  (hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)(hn:r≤2*z+1):
  volume n w (plus cutFrame z p r hz hp hr hn) L d H+Tilt.volume n w cutFrame.nxl p cutFrame.R L d H =
   volume n w cutFrame L d H+Tilt.volume n w z p r L d H:=by
 unfold volume Tilt.volume
 simp only[tiles,nxi,sum_filter,←sum_add_distrib]
 refine sum_congr rfl fun x _=> ?_
 by_cases he:cutFrame.gx5 (x 2) (x 3)<;>by_cases hv:nxh z p r (x 2) (x 3) <;>
  simp[pass,plus,he,hv,nxe hz hp hr]
theorem nxj{a b c d e:ℕ}(h:a+b=c+d)(he:c+d=e+b):a=e:=
 Nat.add_right_cancel (h.trans he)
theorem nyD{a b c d e u:ℕ}(h:a+(b+u)=c+(d+u))(he:c+d=e+b):a=e:=by
 rw[←Nat.add_assoc,←Nat.add_assoc] at h
 exact nxj (Nat.add_right_cancel h) he
theorem nyu(cutFrame cutMore:nwn)(z p r nxl R:ℕ)
  (hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)(hn:r≤2*z+1)
  (hY:cutMore=plus cutFrame z p r hz hp hr hn)(hZ:cutFrame.nxl=nxl)(hR:cutFrame.R=R)
  {n w L m a b c d:ℕ}
  (h₀:aav n w cutFrame L m=a)(h₁:Tilt.aav n w z p r L m=b)
  (h₂:Tilt.aav n w nxl p R L m=c)(h₃:a+b=d+c):
  aav n w cutMore L m=d:=by
 subst cutMore nxl R
 have h:=nyv n w L m cutFrame z p r hz hp hr hn
 rw[h₀,h₁,h₂] at h
 exact nxj h h₃
theorem nwx(cutFrame cutMore:nwn)(z p r nxl R:ℕ)
  (hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)(hn:r≤2*z+1)
  (hY:cutMore=plus cutFrame z p r hz hp hr hn)(hZ:cutFrame.nxl=nxl)(hR:cutFrame.R=R)
  {n w L m a b c d v:ℕ}
  (h₀:aav n w cutFrame L m=a)(h₁:Tilt.aav n w z p r L m=b+v)
  (h₂:Tilt.aav n w nxl p R L m=c+v)(h₃:a+b=d+c):
  aav n w cutMore L m=d:=by
 subst cutMore nxl R
 have h:=nyv n w L m cutFrame z p r hz hp hr hn
 rw[h₀,h₁,h₂] at h
 exact nyD h h₃
theorem nyl(cutFrame cutMore:nwn)(z p r nxl R:ℕ)
  (hz:cutFrame.nxl≤z)(hp:p≤cutFrame.p)(hr:cutFrame.R≤r)(hn:r≤2*z+1)
  (hY:cutMore=plus cutFrame z p r hz hp hr hn)(hZ:cutFrame.nxl=nxl)(hR:cutFrame.R=R)
  {n w L K H a b c d:ℕ}
  (h₀:volume n w cutFrame L K H=a)(h₁:Tilt.volume n w z p r L K H=b)
  (h₂:Tilt.volume n w nxl p R L K H=c)(h₃:a+b=d+c):
  volume n w cutMore L K H=d:=by
 subst cutMore nxl R
 have h:=nyE n w L K H cutFrame z p r hz hp hr hn
 rw[h₀,h₁,h₂] at h
 exact nxj h h₃
variable{ι:Type}{C N:ℕ}
def hLa(k:Type)[Field k](a w:ℕ)(cutFrame:nwn)(L d n:ℕ):=
 aG5 k (tiles a w cutFrame L) (fun x=>n-d*x.degree)
instance nyy:Module.Finite k (hLa k a w cutFrame L d n):=aHg
theorem hLd(hz:cutFrame.nxl≤l):
  hLa k a w cutFrame L d n≤adI.awu k a w l d n:=by
 intro F hF
 apply aG7.mpr
 intro x hx
 obtain⟨ha,hb⟩:=aG7.mp hF x hx
 obtain⟨hd,hw,h₃,_⟩:=afH.mp ha
 exact⟨adI.entry.mpr ⟨hd,hw,(cutFrame.outer _ _ h₃).1.trans hz⟩,hb⟩
theorem hLb(α β:k)(a w:ℕ)(cutFrame:nwn)(L m d n:ℕ):
  (hLa k a w cutFrame L d n).map (aFD α β m)≤targets α a w cutFrame L m:=by
 rintro _ ⟨F,hF,rfl⟩
 rw[F.as_sum,map_sum]
 exact Submodule.sum_mem _ fun x hx=>bfW α β m (aG7.mp hF x hx).1 _
theorem nyx[Fintype ι](pin msg:ι→k)(hz:cutFrame.nxl≤l)
  (a w L m d n:ℕ):
  volume a w cutFrame L d n≤Fintype.card ι*aav a w cutFrame L m +
   finrank k (aHu pin msg m a w l d n):=by
 rw[show volume a w cutFrame L d n=finrank k (hLa k a w cutFrame L d n)
  from (aG6 ..).symm]
 refine(aHb (P:=fun i=>Image (pin i) m) (V:=hLa k a w cutFrame L d n)
  (W:=aHu pin msg m a w l d n) (fun i=>aFD (pin i) (msg i) m)
  (fun _ hF he=>aGp.mpr
   ⟨hLd hz hF,fun i=>aFE.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
 apply Nat.add_le_add_right
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>
  (Submodule.finrank_mono (hLb ..)).trans (bgc ..)
theorem kE0[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144)
  (hz:cutFrame.nxl≤l)(hb:aav a w cutFrame L m=c)(hv:volume a w cutFrame L d n=C)
  (hu:262144*c+N≤C):
  N≤finrank k (aHu pin msg m a w l d n):=by
 have h:=nyx pin msg hz a w L m d n
 rw[hi,hb,hv] at h
 omega
end aaa.adH.Tilt.nwk
end
noncomputable section
namespace aaa.adH.Tilt
open aaa.adI Finset Module
open scoped Classical
variable{a w z p R y m c C:ℕ}
theorem nwO(hg:nwM a w z p R y m)(hr:Rim a w z p R m)
  (ha:bgQ.allowed a w z p m=true)
  (ht:m+w≤a+2*z+4)(hs:m+w+y≤a+4*z)
  (hp:gcx w z p R m=36*(C:ℤ))
  (hv:bgQ.value a w z p m=12*((c+C+bhh a w y m:ℕ):ℤ)):
  aav a w z p R (a+w-y) m=c+bgQ.correction a w p m:=by
 have h:=bgQ.kbi (bgQ.kbe ha)
 rw[nyA ht,hv,bhj] at h
 have h₁:=balance hr
 rw[reindex hr] at h₁
 rw[bky] at hp
 have h₂:=delta hr
 rw[flat,bgU hg,bht,nyz hs] at h₂
 omega
end aaa.adH.Tilt
end
end
section
noncomputable section
namespace aaa.adH.Tilt.Mix
open aaa.adI Finset Module
open scoped Classical
variable{k ι:Type} [Field k]
def vfb:nwn:=⟨15903,18369,25880,28475,31807,36738,by decide,by decide,by decide,by decide⟩
theorem vfi:Tilt.volume 144500 63000 15903 28475 31807 182707 131961 (107381*178276-0)=5837752777834883853292116940:=
 nwP Dp Dp Dp Kq
theorem vfj:Tilt.volume 144500 63000 18369 25880 36738 182707 131961 (107381*178276-0)=6072872417495625311777033298:=
 nwP Dp Dp Dp Kq
theorem vfk:Tilt.volume 144500 63000 15903 25880 31807 182707 131961 (107381*178276-0)=5769880031190780396147233530:=
 nwP Dp Dp Dp Kq
theorem vfh:volume 144500 63000 vfb 182707 131961 (107381*178276-0)=6140745164139728768921916708:=by
 have h:=vfa 144500 63000 vfb 182707 131961 (107381*178276-0)
 rw[show vfb.z=15903 from rfl,show vfb.nxl=18369 from rfl,
  show vfb.p=25880 from rfl,show vfb.P=28475 from rfl,
  show vfb.r=31807 from rfl,show vfb.R=36738 from rfl,
  vfi,vfj,vfk] at h
 exact nxj h Kq
theorem vfe:Tilt.aav 144500 63000 15903 28475 31807 182707 107381=22114896379218127456188:=by
 have hg:nwM 144500 63000 15903 28475 31807 24793 107381:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 144500 63000 15903 28475 31807 107381:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=22114896379218127456188) (C:=1052858947312679106886) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 144500+63000-24793=182707 from rfl] at hbill
 exact hbill
theorem vff:Tilt.aav 144500 63000 18369 25880 36738 182707 107381=23002916918616683579814:=by
 have hg:nwM 144500 63000 18369 25880 36738 24793 107381:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 144500 63000 18369 25880 36738 107381:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=23002916918616683579814) (C:=153568491231763326542) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 144500+63000-24793=182707 from rfl] at hbill
 exact hbill
theorem vfg:Tilt.aav 144500 63000 15903 25880 31807 182707 107381=21859941655079761102779:=by
 have hg:nwM 144500 63000 15903 25880 31807 24793 107381:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 144500 63000 15903 25880 31807 107381:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=21859941655079761102779) (C:=978093507662679568622) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 144500+63000-24793=182707 from rfl] at hbill
 exact hbill
theorem vfd:aav 144500 63000 vfb 182707 107381=23257871642755049933223:=by
 have h:=ve1 144500 63000 vfb 182707 107381
 rw[show vfb.z=15903 from rfl,show vfb.nxl=18369 from rfl,
  show vfb.p=25880 from rfl,show vfb.P=28475 from rfl,
  show vfb.r=31807 from rfl,show vfb.R=36738 from rfl,
  vfe,vff,vfg] at h
 exact nxj h Kq
theorem aSQ[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  43833660221348959227106596≤finrank k (aHu pin msg 107381 144500 63000 63000 131961 (107381*178276)):=
 kE0 (cutFrame:=vfb) pin msg hi Dp vfd vfh Kq
def vfc:nwn:=⟨840,955,1320,1481,1680,1910,by decide,by decide,by decide,by decide⟩
theorem vfr:Tilt.volume 7619 3284 840 1481 1680 9622 131961 (5656*178276-0)=2329898543215899661313:=
 nwP Dp Dp Dp Kq
theorem vfs:Tilt.volume 7619 3284 955 1320 1910 9622 131961 (5656*178276-0)=2391446050669120357531:=
 nwP Dp Dp Dp Kq
theorem vft:Tilt.volume 7619 3284 840 1320 1680 9622 131961 (5656*178276-0)=2291052588546254009603:=
 nwP Dp Dp Dp Kq
theorem vfq:volume 7619 3284 vfc 9622 131961 (5656*178276-0)=2430292005338766009241:=by
 have h:=vfa 7619 3284 vfc 9622 131961 (5656*178276-0)
 rw[show vfc.z=840 from rfl,show vfc.nxl=955 from rfl,
  show vfc.p=1320 from rfl,show vfc.P=1481 from rfl,
  show vfc.r=1680 from rfl,show vfc.R=1910 from rfl,
  vfr,vfs,vft] at h
 exact nxj h Kq
theorem vfn:Tilt.aav 7619 3284 840 1481 1680 9622 5656=8828102351078527:=by
 have hg:nwM 7619 3284 840 1481 1680 1281 5656:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 840 1481 1680 5656:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=8828102351078527) (C:=369548323360783) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1281=9622 from rfl] at hbill
 exact hbill
theorem vfo:Tilt.aav 7619 3284 955 1320 1910 9622 5656=9061630766044181:=by
 have hg:nwM 7619 3284 955 1320 1910 1281 5656:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 955 1320 1910 5656:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=9061630766044181) (C:=63934959467082) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1281=9622 from rfl] at hbill
 exact hbill
theorem vfp:Tilt.aav 7619 3284 840 1320 1680 9622 5656=8682458343698355:=by
 have hg:nwM 7619 3284 840 1320 1680 1281 5656:=
  ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
   by decide,by decide,by decide,by decide⟩
 have hr:Rim 7619 3284 840 1320 1680 5656:=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hbill:=veZ (c:=8682458343698355) (C:=335543245732737) hg hr Dp Dp Dp Dp
  Kq Kq
 rw[show 7619+3284-1281=9622 from rfl] at hbill
 exact hbill
theorem vfl:aav 7619 3284 vfc 9622 5656=9207274773424353:=by
 have h:=ve1 7619 3284 vfc 9622 5656
 rw[show vfc.z=840 from rfl,show vfc.nxl=955 from rfl,
  show vfc.p=1320 from rfl,show vfc.P=1481 from rfl,
  show vfc.r=1680 from rfl,show vfc.R=1910 from rfl,
  vfn,vfo,vfp] at h
 exact nxj h Kq
theorem aSR[Fintype ι](pin msg:ι→k)(hi:Fintype.card ι=262144):
  16660167134212416409≤finrank k (aHu pin msg 5656 7619 3284 3284 131961 (5656*178276)):=
 kE0 (cutFrame:=vfc) pin msg hi Dp vfl vfq Kq
end aaa.adH.Tilt.Mix
end
end
