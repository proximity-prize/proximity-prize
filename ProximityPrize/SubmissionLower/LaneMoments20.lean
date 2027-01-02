import ProximityPrize.SubmissionLower.UpperBid20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 48000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Geo.ahm.hIU
open ahk.Geo.ahm.ahl (aaE dQV hIS)
theorem bGD:dQV 88021 28892=443663901883923216 :=Kq
theorem kUv:hIS 88021 28892 2127239393 7 1 12575 0x2be2628d5078f73eb6c9a54 0x22b47cadbe6b9ee79f6de998a0:=
 hIS.extend (hIS.zero 88021 28892 2127239393 7 1) 12575 0x2be2628d5078f73eb6c9a54 0x22b47cadbe6b9ee79f6de998a0 Kq Kq
theorem kWE:hIS 88021 28892 2127239393 8 1 10285 0x2775cae05615ff5636a0340 0x1bb77251f3c4882e99360cdd58:=
 hIS.extend (hIS.zero 88021 28892 2127239393 8 1) 10285 0x2775cae05615ff5636a0340 0x1bb77251f3c4882e99360cdd58 Kq Kq
theorem kWt:hIS 88021 28892 2127239393 8 1 11003 0x2776bf33b1bf0fc6eab4250 0x1bb9e0681142b9fe9648ce2b18:=
 hIS.extend kWE 718 0xf4535ba91070b413f10 0x26e161d7e31cffd12c14dc0 Kq Kq
end ahk.Geo.ahm.hIU
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm
open baw baw.baA abk.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
open ghP.Curve (Model nfQ nf5 value)
open dRo.dTh (bb9 dVZ)
open bd8.dTh (nfR nfX)
open bd8.bd9 (bec)
private theorem nf1{d:ℕ}(h:d3k*d<1):
  1000*(11048*d)<129*bb9:=by
 rw[d3k,div_mul_eq_mul_div] at h
 have hv:=(div_lt_iff₀ (by positivity)).mp h
 norm_num[bb9] at hv ⊢
 exact_mod_cast (show(1000:ℚ)*(11048*d)<274861129857 by linarith only[hv])
private theorem nf2{h d:ℕ}(hh:h≤1144)(hl:d3k*d<1):
  1000*nfX 178276 (131071+h) (d,0,0,0)<129*bb9:=by
 have ha:=nfZ hh d
 have hb:=nf1 hl
 unfold bb9 at *
 omega
variable{r:I→K}{B V:Polynomial K}{g G₀:a5j}
variable{w:K}{a h:ℕ}{Δ Γ:Finset K}{f:MvPolynomial (Fin 2) Ω}
/- The value-plane proof only needs the upper degree bound for the Chord. -/
private theorem nf0(q:Chord r g Γ B V G₀ a w)
  (akt:∀z∈Γ,178276≤(marks r (g z)).card)(hdeg:B.natDegree≤a+h)(hh:h≤1144)
  (hs:Δ⊆Γ)(hf:f≠0)(hl:d3k*depth f<1)
  (hv:∀z∈Δ,aeval (pair g w z) f=0):
  (Δ.card:ℚ)≤cost (d3k*depth f)*area f+(length f+depth f):=by
 rcases Nat.eq_zero_or_pos (degreeOf 1 f) with he|he
 · simpa[area,depth,he] using horizontal hf he hv
 let M:Model:=⟨r,h,w⟩
 let G:nfQ M Γ:=⟨g,fun z hz=>
  { bad:=⟨marks r (g z),akt z hz⟩
    ggZ:=by
     right
     have hg:=q.degree z hz
     simp only[M]
     omega
    gg0:=fun i hi=>(Finset.mem_filter.mp hi).2 },q.inj⟩
 obtain⟨F,hn,h₁,h₂,hd,ha,hf⟩:=descend hf
 have hy (z:K):((algebraMap dVZ Ω) ∘ nf5 value M G z ∘ nf7)=pair g w z:=by
  funext i
  fin_cases i<;>rfl
 have hp:1000*nfX 178276 (131071+M.gfZ.toNat) (degreeOf 1 f,0,0,0)<129*bb9:=by
  simpa only[M,Int.toNat_natCast] using nf2 hh hl
 have hz:degreeOf 1 f<bb9:=by
  have hx:=nf1 hl
  unfold depth bb9 at *
  omega
 have ht:=ghP.Curve.nf6 M G (by simp[M]) (by simp[M];omega) hs hn h₁ h₂ hd ha
  he (Nat.le_succ _) hz hp le_rfl (fun z hz=>hf _ (by rw[hy];exact hv z hz))
 have ht':10000*(Δ.card:ℚ)≤10000*(degreeOf 1 f:ℚ)+10000*(degreeOf 0 f:ℚ) +
   (nfR 178276 (131071+h) (degreeOf 1 f,0,0,0):ℚ)*degreeOf 1 f*degreeOf 0 f:=by
  exact_mod_cast (show 10000*Δ.card≤10000*degreeOf 1 f+10000*degreeOf 0 f +
   nfR 178276 (131071+h) (degreeOf 1 f,0,0,0)*degreeOf 1 f*degreeOf 0 f by
    simpa only[M,Int.toNat_natCast] using ht)
 have hc:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (nfY hh hl)
   (Nat.cast_nonneg (α:=ℚ) (degreeOf 1 f))) (Nat.cast_nonneg (α:=ℚ) (degreeOf 0 f))
 unfold area length depth at *
 push_cast
 linarith only[ht',hc]
namespace dRh.nfe
open ahk.Geo.ahm.Interp
open a6D.adI
theorem dV6(ch:Chord r g Γ B V G₀ a w)
  (akt:∀z∈Γ,178276≤(marks r (g z)).card)
  (hdeg:B.natDegree≤a+h)(hh:h≤1144)(hs:Δ⊆Γ):
  Quote Δ (fun z=> ![dV3 (Polynomial.C (abZ w z)),
    dV3 (a6C.a7X (g z))]) d3k:=by
 intro f hf hw hz
 refine nf0 ch akt hdeg hh hs hf hw ?_
 intro z h
 rw[MvPolynomial.aeval_eq_eval,Interp.aiC]
 exact hz z h
end dRh.nfe
end ahk.Geo.ahm
end
end
end
