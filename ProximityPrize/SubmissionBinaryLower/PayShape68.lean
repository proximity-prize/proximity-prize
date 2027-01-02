import ProximityPrize.SubmissionBinaryLower.GainShape68
set_option Elab.async false
set_option linter.all false
section UnitRowShape68
namespace ProximityPrize.SubmissionBinaryLower.DC
open Polynomial ubi ubw ucq
open ucK uck ucz DG
open ufW Fa
open scoped BigOperators Classical
section
variable {K:Type} [Field K] [CharP K 2]
noncomputable section
open MX LA KW Fe.Gl
namespace ufN
section
namespace m6p
section
def charge(d k:ℕ):ℤ:=(4300-free 2200 860 k:ℕ)*(height d k:ℤ)
lemma chunk(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(4300-free 2200 860 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold charge
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma total(d:ℕ)(m:36<=d):
  ∑ k∈Finset.range 19590,charge d k<=128099556530990225+12374983094790000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 5360,charge d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:4300-free 2200 860 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=21740000002+460114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let l:ℤ:=21666740002+460114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21641740002+460114800*(d:ℤ)-2065700*13028
 have b:=chunk d 5360 8800 5 (-26800) 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have c:=chunk d 8800 9028 0 17200 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=chunk d 9028 13028 0 17200 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have h:=chunk d 13028 19590 0 17200 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 13028<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 9028<=13028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=9028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 5360<=8800 by decide),z]
 unfold ant at b c h j
 dsimp[e,f,g] at b c h j
 linarith only[b,c,h,j]
end
section
abbrev Rows(q d:ℕ):=rows 2200 860 19589 q (height d)
lemma MS(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(256199113061980450+24749966189580000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(4300-free 2200 860 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
end
end m6p
namespace m6d
section
def charge(d k:ℕ):ℤ:=(5550-free 2200 1110 k:ℕ)*(height d k:ℤ)
lemma chunk(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(5550-free 2200 1110 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold charge
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma total(d:ℕ)(m:36<=d):
  ∑ k∈Finset.range 19590,charge d k<=166737581953878663+16610771186415000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 4360,charge d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:5550-free 2200 1110 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=21740000002+460114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let l:ℤ:=21666740002+460114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21641740002+460114800*(d:ℤ)-2065700*13028
 have b:=chunk d 4360 8800 5 (-21800) 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have c:=chunk d 8800 9028 0 22200 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=chunk d 9028 13028 0 22200 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have h:=chunk d 13028 19590 0 22200 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 13028<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 9028<=13028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=9028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 4360<=8800 by decide),z]
 unfold ant at b c h j
 dsimp[e,f,g] at b c h j
 linarith only[b,c,h,j]
end
section
abbrev Rows(q d:ℕ):=rows 2200 1110 19589 q (height d)
lemma MS(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(333475163907757326+33221542372830000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(5550-free 2200 1110 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
end
end m6d
namespace m6e
section
def charge(d k:ℕ):ℤ:=(6150-free 2200 1230 k:ℕ)*(height d k:ℤ)
lemma chunk(d i j:ℕ)(a b c e:ℤ)(g:i<=j)
  (bound:∀k∈Finset.Ico i j,
   (4:ℤ)*(6150-free 2200 1230 k:ℕ)<=a*k+b/\2*(height d k:ℤ)<=c*k+e):
  48*(∑k∈Finset.Ico i j,charge d k)<=ant a b c e j-ant a b c e i:=by
 rw[<-Finset.sum_Ico_sub (ant a b c e) g,Finset.mul_sum]
 refine Finset.sum_le_sum fun k f=>?_
 rw[delta]
 unfold charge
 obtain⟨l,r⟩:=bound k f
 have t:=mul_le_mul l r (by positivity) (le_trans (by positivity) l)
 linarith only[t]
set_option maxHeartbeats 1300000 in
lemma total(d:ℕ)(m:36<=d):
  ∑ k∈Finset.range 19590,charge d k<=185137484446109113+18746094955995000*(d:ℤ):=by
 have z: ∑ k∈Finset.range 3880,charge d k=0:=by
  refine Finset.sum_eq_zero fun k a=>?_
  rw[Finset.mem_range] at a
  have e:6150-free 2200 1230 k=0:=by unfold free;omega
  simp[charge,e]
 let e:ℤ:=21740000002+460114800*(d:ℤ)
 let f:ℤ:=e-2094152*13028
 let l:ℤ:=21666740002+460114800*(d:ℤ)-2065700*13028
 let g:ℤ:=21641740002+460114800*(d:ℤ)-2065700*13028
 have b:=chunk d 3880 8800 5 (-19400) 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have c:=chunk d 8800 9028 0 24600 1017125 g (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,g];split_ifs<;>omega)
 have j:=chunk d 9028 13028 0 24600 1045577 f (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e,f];split_ifs<;>omega)
 have h:=chunk d 13028 19590 0 24600 (-1048575) e (by decide)
  (fun k a=>by rw[Finset.mem_Ico] at a;dsimp[free,height,e];split_ifs<;>omega)
 rw[<-Finset.sum_range_add_sum_Ico (charge d) (show 13028<=19590 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 9028<=13028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 8800<=9028 by decide),
  <-Finset.sum_range_add_sum_Ico (charge d) (show 3880<=8800 by decide),z]
 unfold ant at b c h j
 dsimp[e,f,g] at b c h j
 linarith only[b,c,h,j]
end
section
abbrev Rows(q d:ℕ):=rows 2200 1230 19589 q (height d)
lemma MS(q d:ℕ)(a:36<=d):
  (2:ℤ)*Fintype.card (Rows q d)<=q*(370274968892218226+37492189911990000*(d:ℤ)):=by
 have E:Fintype.card (Rows q d)=(∑ k∈Finset.range 19590,(6150-free 2200 1230 k)*height d k)*q:=by
  unfold Rows rows
  rw[Fintype.card_sigma,<-Fin.sum_univ_eq_sum_range,Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _=>by rw[Fintype.card_prod,Fintype.card_fin,Fintype.card_prod,
   Fintype.card_fin,Fintype.card_fin,mul_comm q _,<-mul_assoc]
 rw[E]
 push_cast
 have h:=mul_le_mul_of_nonneg_left (total d a) (Nat.cast_nonneg (α:=ℤ) q)
 unfold charge at h
 linarith only[h]
end
end m6e
def brq(rate:Option Bool):ℕ:=match rate with
 | none=>860
 | some false=>1110
 | some true=>1230
def bAE(rate:Option Bool)(d:ℕ):ℕ:=match rate with
 | none=>46555*d/100000
 | some false=>62490*d/100000
 | some true=>70523*d/100000
def b0q(b:Bool)(a:Option (Option Bool)):ℕ:=
 match a with
 | none=>ufI b
 | some r=>brq r
def bNy(b:Bool)(a:Option (Option Bool))(d:ℕ):ℕ:=
 match a with
 | none=>ue2 b d
 | some r=>bAE r d
lemma iNF(b:Bool)(a:Option (Option Bool)):b0q b a<=1642:=by
 cases a with
 | none=>cases b<;>decide
 | some r=>rcases r with _|(_|_)<;>cases b<;>decide
lemma b4m(b:Bool)(a:Option (Option Bool))(q d:ℕ)(c:36<=d):
  (2:ℤ)*Fintype.card (rows 2200 (b0q b a) 19589 q (height (d+1)))<=
   q*(546015220487565008+53163244486338000*(bNy b a d:ℤ)):=by
 cases a with
 | none=>exact u1q b q d c
 | some r=>
  rcases r with _|(_|_)
  ·apply(m6p.MS q (d+1) (by omega)).trans
   apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
   simp only[bNy,bAE]
   omega
  ·apply(m6d.MS q (d+1) (by omega)).trans
   apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
   simp only[bNy,bAE]
   omega
  ·apply(m6e.MS q (d+1) (by omega)).trans
   apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg q)
   simp only[bNy,bAE]
   omega
end
end ufN
end
end
end ProximityPrize.SubmissionBinaryLower.DC
end UnitRowShape68
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
private lemma uvr{R:Type} [Fintype R](m s b J T:ℕ)
  (e:2*m<=J+s)(d:b<=m)(n:ℕ)(g:R->ℕ)
  (a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (DG.acV (g j) s b J T)) =
  n*(MY m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  DG.aUG m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace uiv
open DC.u3Z
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
private lemma u7J{x y u v W R C b paid c:ℕ}{e dt d a:ℤ}
 (h1:u<=2*x)(h2:2*y<=v)(h3:2*(b:ℤ)<=e)(h4:(paid:ℤ)+a<=dt)
 (h5:2*(c:ℤ)<=d)
 (p:(v:ℤ)+2*(((W:ℤ)-R)+C+dt)+e+d-2*a<(u:ℤ)):
 W+C+(c+(b+paid))+y< x+R:=by omega
lemma bOs(q H e β:ℕ):
  2*(Fintype.card (Rows e (β*2200) (460000000*q+2200*H)):ℤ)<=uky q H e β:=by
 have t:=byJ e (β*2200) (460000000*q+2200*H)
 zify at t
 unfold uky
 linarith only[t]
lemma u8x(y:q=1\/q=2)(C:5242874<=f.WF)(wb:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(v:5*q<=mixed q f.F)(l:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β<=1)(A:aUI f U S P t p β)
  (wa:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=125000000)(E:Type) [Fintype E](n:(2:ℤ)*Fintype.card E<=amx q o d (2*count f.k 0+t.natDegree))
  (z:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β):
  let H:=mixed q f.F
  let T:=460000000*q
  let W:=amA f U L t.natDegree B+11000*e
  let R:=↥(regular f);
    (∑ i,Fintype.card (FC (tY f U i) 2200 q T)) +
     (∑ r:R,Fintype.card (DG.acV (tY f U r.val) 2200 191 10789 (T+2200*H))) +
     Fintype.card (Rows e (β*2200) (T+2200*H)⊕E⊕p.aBU 2200 10789 (T+2200*H) 6390 8700) +
     Fintype.card (Tg wY (W-wdeg wY f.F) 2199 q (T-H) 10784) <
    Fintype.card (Tg wY W 2200 q T 10789) +
     ∑ i,Fintype.card (FC (tY f U i-f.k i) 2199 q (T-H)):=by
  let H:=mixed q f.F
  let T:=460000000*q
  let W:=amA f U L t.natDegree B+11000*e
  have g:=u8B f y C U L t.natDegree B o d e β bl height v _ (part f l) z
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have G:382*1804152<=382*(regular f).card+B+8800*t.natDegree:=by have:=part f l;omega
  have hd:1048575*10789<=W/\1048575*10784<=W-f.WF/\f.WF<=W:=by
   unfold W amA ufJ A48
   omega
  obtain⟨hsr,hcr,hWle⟩:=hd
  have Q:q*10789<=T+1:=by rcases y with rfl | rfl<;>decide
  have O:q*10784<=T-H+1:=by rcases y with rfl | rfl<;>omega
  have w (i:I):
    Ka q T H (tY f U i) (f.k i) =
     (Fintype.card (FC (tY f U i) 2200 q T):ℤ) -
      Fintype.card (FC (tY f U i-f.k i) 2199 q (T-H)):=by
   have hd:tY f U i<=7200:=by unfold tY;split_ifs<;>omega
   have M:q*(2200+2*tY f U i)<=T+1:=by rcases y with rfl | rfl<;>omega
   have N:q*(2199+2*(tY f U i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (tY f U i) (f.k i)
    rcases y with rfl | rfl<;>omega
   have a:=TB (tY f U i) 2200 q T M
   have b:=TB (tY f U i-f.k i) 2199 q (T-H) N
   unfold Ka
   zify [hT] at a b
   linarith only[a,b]
  have x:=(uki wY W 2200 q T 10789 (by decide) hsr).1
  have u:=(uki wY (W-f.WF) 2199 q (T-H) 10784 (by decide) hcr).2
  have V:=un8 W q T hsr Q
  have J:=un5 W f.WF q T H hWle hT hcr O
  let R:= ↥(regular f)
  have m:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have h (r:R):tY f U r.val=3791:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1
   simp[tY,hr,r.property]
  have c:
    (∑ r:R,Fintype.card (DG.acV (tY f U r.val) 2200 191 10789 (T+2200*H))) =
     (regular f).card*(MY 3791 2200 191 10789*(T+2200*H+1)):=by
   exact uvr 3791 2200 191 10789 (T+2200*H) (by decide)
    (by decide) _ (fun r:R=>tY f U r.val) m h
  dsimp only
  rw[f.fw,c,Fintype.card_sum,Fintype.card_sum]
  have j:(aay wY (W-f.WF) 2199 q (T-H) 10784 2:ℤ) +
     2*((∑ i,Ka q T H (tY f U i) (f.k i)) +
      ((regular f).card:ℤ)*(MY 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1) +
      agh q H (count f.k 0) U.card t.natDegree)+amx q o d (2*count f.k 0+t.natDegree)+
       uky q H e β-2*ula q H U.card t.natDegree β <
     (aay wY W 2200 q T 10789 1:ℤ):=by
    rw[un7 f U u1 T H l]
    change (aay 1048575 (W-f.WF) 2199 q (T-H) 10784 2:ℤ)+_+_+_-_ <
     (aay 1048575 W 2200 q T 10789 1:ℤ)
    rw[V,J]
    unfold uhF RF at g
    dsimp only[T,H,W,exceptional,amA] at g ⊢
    push_cast at g ⊢
    linarith only[g]
  simp only[w,Finset.sum_sub_distrib,<- Nat.cast_sum] at j
  have s:(((regular f).card*(MY 3791 2200 191 10789*(T+2200*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(MY 3791 2200 191 10789:ℤ)*((T:ℤ)+2200*H+1):=by
    push_cast;ring
  rw[<-s] at j
  exact u7J x u n A (bOs q H e β) j
end uiv
end ProximityPrize.SubmissionBinaryLower.ueX
section
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz LA Sf
open KW MX LG
open BE (jS)
open udj (regular three interpolate)
open ucg (count)
open ubx (linePow udz)
open Og (aax)
open Fa (GU Da)
open Fe.Gl (tG)
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD tH
open uht
namespace uiv
variable {u₀ u₁:I->K}{q:ℕ}(f:Model u₀ u₁ q)
section
lemma bAC(hq:q=1\/q=2)(wd:5242874<=f.WF)(wc:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(lower:5*q<=mixed q f.F)(c:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(bl:β<=1)(wb:aUI f U S P t p β)
  (wm:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=125000000)(E:Type) [Fintype E](we:(2:ℤ)*Fintype.card E<=amx q o d (2*count f.k 0+t.natDegree))
  (C:DC.ulB.al8 f.F S (f.WF-1048574) e β)
  (wa:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o d e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(wy:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (wq:∀z∈S,A48<=(Az z).card)
  (u:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (n:∀z∈S,three f⊆Az z)
  (V:K->ℕ)(wp:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+V z)
  (l:∀ z∈S,∀ i,f.k i=0->i∈Az z->(alk f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card)(tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=261300000)
  (tr:t.natDegree<=6755)(ws:effective f U L t.natDegree B<=21805000000)
  (wx:DC.azj E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (effective f U L t.natDegree B)
   (460000000*q+2200*mixed q f.F) 12990 V):uj2 u₀ u₁ q S P Az:=by
  let H:=mixed q f.F
  let T:=460000000*q
  let W:=amA f U L t.natDegree B
  let R:=↥(regular f)
  have M:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have y:=u8x f hq wd wc height lower c U S P t p u1 ed dd L B o d e β bl wb wm E we wa
  have wr:T+2200*H+H< Fintype.card K:=by
   rw[BF64.card_ext3]
   unfold T H
   omega
  have wl:T+2200*H+(10789+4*2200)*H< S.card:=by unfold T H;omega
  have A (z:K)(g:z∈S):U⊆Az z:=by
   intro i v
   apply(u z g i).mpr
   rw[<-udz]
   exact p.force i v z g
  have O:wY*(10789+4*2200)<=W+2200*(f.WF-(wY-1)):=by
   have N:382*1804152<=382*(regular f).card+B+8800*t.natDegree:=by have:=part f c;omega
   unfold W amA ufJ A48 wY
   omega
  obtain⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=DC.lko
   (w:=wY) (W:=W) (WF:=f.WF) (s:=2200) (q:=q) (T:=T) (H:=H) (J:=10789) (d:=6390)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (tY f U) (ufg f)
   (Subtype.val:R->I) (fun _=>191) (regular f) 191
   (fun i v=>⟨⟨i,v⟩,rfl,rfl⟩)
   (fun i v=>by
    by_cases hr:i∈regular f
    ·exact⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    ·exact(v (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=>(Finset.mem_filter.mp r.property).2.1)
   (fun r=>(Finset.mem_filter.mp r.property).2.2) U S P t p wr
   (by rw[BF64.card_ext3];omega) wl (by unfold H;omega) (by decide) (by decide)
   (high f) (cRK f U) wx rfl rfl rfl O C y
  clear y O wb C wa
  have G:E.card<=2097152*(42*q):=by
   have wo:Fintype.card R<=2097152:=by
    rw[M];exact(Finset.card_le_univ _).trans (le_of_eq ahk.ahW)
   exact exc.trans (Nat.mul_le_mul wo height)
  have wg: ∀ j a,((Q.coeff j).coeff a).natDegree<=460092400*q:=by
   intro j a
   have:T+2200*H<=460092400*q:=by dsimp only[T,H];omega
   exact(zcap j a).trans this
  have wi:tG Q wY<=24100000000:=by
   have h1:tG Q wY+382*(regular f).card <=
     W+2200*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   have N:382*1804152<=382*(regular f).card+B+8800*t.natDegree:=by have:=part f c;omega
   have rg:1310000<=(regular f).card:=by omega
   change W+2200*(f.WF-1048574)<=21805000000 at ws
   omega
  have wf: ∀z∈S,z∉E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z g he
   refine roots z he g (Az z) (deg z g) (wy z g)
    (fun i=>by rw[udz];exact u z g i) (l z g) ?_
   have wj:=un6 f U u1 c wd wc _ (Az z) (le_refl _) (wq z g) (n z g) (A z g)
   unfold W amA
   have hl:=wp z g
   unfold ufJ A48 at wj ⊢
   omega
  have wh:(W:ℤ)=7200*A48-1+382*((regular f).card:ℤ)+5580*L+
    1400*((three f).card:ℤ)+10200*U.card+8800*t.natDegree+B:=by
   unfold W amA ufJ A48
   omega
  have wn: ∀ z∈S,(tG Q wY:ℤ) -
    (∑ i∈Az z,(Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(3600:ℤ)*((Az z).card-(A48:ℤ))<=261300000:=by
   intro z g
   have wk (i:I)(v:i∈Az z):
     (7200:ℤ)+2200*ucU.charge (f.k i) +
      (if i∈three f then (1400:ℤ) else 0)+(if i∈U then (10200:ℤ) else 0)-(if f.k i=0 then (0:ℤ) else 0) <=
      Da Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i (fun hk h=>l z g i hk v (by rw[h,eval_zero]))
    have hk:=c i
    have b (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
    unfold DC.OZ UL tY at o
    unfold ucU.charge
    rw[min_eq_left hk]
    by_cases hj:i∈U
    ·have h:=u1 i hj
     have nr:=b (by omega)
     simp[h,hj,three,nr] at o ⊢
     omega
    interval_cases h:f.k i
    ·have nr:=b (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·have nr:=b (by decide);simp[h,nr,three,hj] at o ⊢;omega
    ·by_cases hr:i∈regular f<;>simp[h,hr,three,hj] at o ⊢<;>omega
    ·have nr:=b (by decide);simp[h,nr,three,hj] at o ⊢;omega
   have m:=Finset.sum_le_sum (fun i v=>wk i v)
   rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (n z g),
    <- Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (A z g),
    <- Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at m
   simp only[nsmul_eq_mul] at m
   have wu:=urQ f c (Az z)
   have ww:=tl z g
   rw[<-wu] at ww
   have wv:wY-1<=f.WF:=f.lower
   have x:=Int.ofNat_le.mpr wt
   push_cast [Nat.cast_sub wv] at x
   rw[wh,show ((wY-1:ℕ):ℤ)=1048574 by decide] at x
   push_cast at m ⊢
   have aa:((Az z).filter fun i=>f.k i=0).card<=count f.k 0:=by
    apply Finset.card_le_card
    intro i v
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp v).2⟩
   have bb:=wp z g
   omega
  exact⟨Q,E,qn,qd,G,wg,wi,wf,wn⟩
end
section
open ucb
lemma alA(V:q=1\/q=2)(M:5242874<=f.WF)(J:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(s:5*q<=mixed q f.F)(j:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(b:Bool)(a:Option (Option Bool))(bl:β<=1)(G:aUI f U S P t p β)
  (w:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=125000000)
  (v:DC.ulB.al8 f.F S (f.WF-1048574) e β)
  (C:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (DC.ufN.bNy b a d) e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(R:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (y:∀z∈S,A48<=(Az z).card)
  (r:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (n:∀z∈S,three f⊆Az z)
  (c:K->ℕ)(Q:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+c z)
  (m:∀ z∈S,∀ i,f.k i=0->i∈Az z->(alk f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:100000000000<=S.card)(tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=261300000)
  (tr:t.natDegree<=6755)(N:effective f U L t.natDegree B<=21805000000)
  (wa:effective f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)<=21800000000+4000*13000)
  (cap:effective f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)<=22281000000+13028*13000)
  (mode:(o=0/\d=0/\c=0)\/(o=1/\36<=d/\d<=11650 /\
    ∃g:DC.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=382597 /\
     g.aZz A f.F BinaryIRSProfile.domain P t (DC.ufN.b0q b a) c)):
  PC u₀ u₁ q S P Az (4580000000000000000*q):=by
 apply bBT V
 have h (E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=amx q o (DC.ufN.bNy b a d) (2*count f.k 0+t.natDegree))(mov:DC.azj E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (effective f U L t.natDegree B)
   (460000000*q+2200*mixed q f.F) 12990 c):
   uj2 u₀ u₁ q S P Az:=
  bAC f V M J height s j U S P t p u1 ed dd L B o (DC.ufN.bNy b a d) e β bl G w E cheap v C
    Az deg R y r n c Q m (by omega) tl tr N mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨rfl,x,O,g,T,A,nz,W,pa⟩
 ·exact h Empty (by simp[amx];positivity) (DC.cMt _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (DC.rows 2200 (DC.ufN.b0q b a) 19589 q (DC.ufN.height (d+1)))<=amx q 1 (DC.ufN.bNy b a d) (2*count f.k 0+t.natDegree):=by
  simp only[amx,Nat.cast_one,mul_one,if_neg (by decide:¬(2:ℕ)<=1)]
  exact DC.ufN.b4m b a q d x
 apply h _ hc
 obtain⟨l,u⟩:=floor f j
 have H:20500000000<=effective f U L t.natDegree B:=by
  have:=part f j
  unfold effective amA ufJ A48
  omega
 rw[<-T]
 exact DC.ufN.u7L (DC.ufN.b0q b a) (DC.ufN.iNF b a) g wY _ 19589 12990 c A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) x O nz W (T.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
lemma c0H(V:q=1\/q=2)(M:5242874<=f.WF)(J:f.WF<=5625471)
  (height:mixed q f.F<=42*q)(s:5*q<=mixed q f.F)(j:∀i,f.k i<=3)
  (U:Finset I)(S:Finset K)(P:K->K[X])(t:K[X])(p:Data f U S P t)
  (u1:∀i∈U,f.k i=1)(ed:p.E.natDegree=U.card)(dd:p.D.natDegree+p.E.natDegree<=t.natDegree)
  (L B o d e β:ℕ)(a:Bool)(bl:β<=1)(G:aUI f U S P t p β)
  (w:382*(count f.k 0+count f.k 1+count f.k 3+exceptional f)<=382*293000+B+8800*t.natDegree/\B<=125000000)
  (v:DC.ulB.al8 f.F S (f.WF-1048574) e β)
  (C:ugR (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) L U.card t.natDegree B o (DC.ufN.ue2 a d) e β)
  (Az:K->Finset I)(deg:∀z∈S,(P z).natDegree<=wY)(R:∀z∈S,evalContact (ubu f.F z) (P z)=0)
  (y:∀z∈S,A48<=(Az z).card)
  (r:∀z∈S,∀i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)
  (n:∀z∈S,three f⊆Az z)
  (b:K->ℕ)(Q:∀ z∈S,5580*L+B<=5580*((Az z).filter fun i=>f.k i=0).card+b z)
  (m:∀ z∈S,∀ i,f.k i=0->i∈Az z->(alk f.F (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) 1).eval z≠0)
  (sz:7000000000<=S.card)(tl:∀z∈S,2200*G_val f.WF f.k (Az z)+0*(count f.k 0:ℤ)+8800*t.natDegree+(5580*L+B:ℕ)<=261300000)
  (tr:t.natDegree<=6755)(N:effective f U L t.natDegree B<=21805000000)
  (wa:effective f U L t.natDegree B+4000*(count f.k 0+count f.k 1+count f.k 3)<=21800000000+4000*13000)
  (cap:effective f U L t.natDegree B+13028*(count f.k 0+count f.k 1+count f.k 3)<=22281000000+13028*13000)
  (mode:(o=0/\d=0/\b=0)\/(2<=o/\36<=d/\d<=11650 /\
    ∃g:DC.Graph K q d,g.S=S/\∃A:K[X],A≠0/\A.natDegree<=382597 /\
     g.ech o A f.F BinaryIRSProfile.domain P t (DC.ufN.ufI a) b)):
  PC u₀ u₁ q S P Az (4580000000000000000*q):=by
 apply bBT V
 have h (E:Type) [Fintype E](cheap:(2:ℤ)*Fintype.card E<=amx q o (DC.ufN.ue2 a d) (2*count f.k 0+t.natDegree))(mov:DC.azj E f.F BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (high f) S P t 2200 19589 wY (effective f U L t.natDegree B)
   (460000000*q+2200*mixed q f.F) 12990 b):
   uj2 u₀ u₁ q S P Az:=
  bAC f V M J height s j U S P t p u1 ed dd L B o (DC.ufN.ue2 a d) e β bl G w E cheap v C
    Az deg R y r n b Q m sz tl tr N mov
 rcases mode with ⟨rfl,rfl,rfl⟩|⟨ho,x,O,g,T,A,nz,ad,pa⟩
 ·exact h Empty (by simp[amx,DC.ufN.ue2]) (DC.cMt _ _ _ _ _ _ _ _ _ _ _ _ _)
 have hc:(2:ℤ)*Fintype.card (DC.rows 2200 (DC.ufN.ufI a) 19589 q (DC.ufN.height (d+1)) ⊕ DC.Graph.dFC q d o)<=amx q o (DC.ufN.ue2 a d) (2*count f.k 0+t.natDegree):=by
  have c:=DC.ufN.u1q a q d x
  have W:DC.ufN.ue2 a d=d:=by
    unfold DC.ufN.ue2
    split_ifs<;>omega
  rw[Fintype.card_sum,W]
  simp only[DC.Graph.dFC,Fintype.card_prod,Fintype.card_fin,amx,if_pos ho]
  rw[W] at c
  push_cast
  linarith only[c]
 apply h _ hc
 obtain⟨l,u⟩:=floor f j
 have H:20500000000<=effective f U L t.natDegree B:=by
  have:=part f j
  unfold effective amA ufJ A48
  omega
 rw[<-T]
 exact DC.ufN.frp o (DC.ufN.ufI a) (by cases a<;>decide) g wY _ 19589 12990 b A BinaryIRSProfile.domain (linePow u₀ u₁ q)
  (high f) (ubx.ugF _ _ _) x O nz ad (T.symm ▸ sz)
  (by rw[BF64.card_ext3];decide) (by omega) (by omega) (by omega) u (by omega) rfl rfl rfl f.F P t f.slope.le f.invariant pa _ (by omega)
