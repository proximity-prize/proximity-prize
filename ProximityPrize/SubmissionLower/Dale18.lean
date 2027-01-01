import ProximityPrize.SubmissionLower.FiveMark18
import ProximityPrize.SubmissionLower.DiscUniform18
import ProximityPrize.SubmissionLower.SevenMiddle18
import ProximityPrize.SubmissionLower.SevenSales13
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
noncomputable section
namespace Aster71.Contact.FluxFive18
open Disc18 Swell High18 Reach18 DiscDone18 DiscMark18 Biv
theorem nv57:Triad18.Profile 132145 4 1504 3872 2312 16184 2227277720:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨3816,0,12368,1,by decide+kernel⟩
 · exact⟨6936,4624,48496,3,by decide+kernel⟩
 · exact⟨2312,0,20000,1,by decide+kernel⟩
theorem nv59:Triad18.Profile 132145 5 2863 2853 2142 14995 2159940000:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨4995,5,10000,1,by decide+kernel⟩
 · exact⟨4284,2853,31432,2,by decide+kernel⟩
 · exact⟨8568,1,80001,4,by decide+kernel⟩
 · exact⟨14995,0,214303,9,by decide+kernel⟩
theorem nv6c:Triad18.Profile 132145 6 2897 2641 2231 14872 2159949378:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨4872,128,10000,1,by decide+kernel⟩
 · exact⟨2231,1239,15701,1,by decide+kernel⟩
 · exact⟨14872,0,140745,7,by decide+kernel⟩
 · exact⟨14872,0,215719,9,by decide+kernel⟩
 · exact⟨1352,0,28991,1,by decide+kernel⟩
theorem nv6d:Triad18.Profile 132145 6 3591 2997 1706 14703 2123491342:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨4703,297,10000,1,by decide+kernel⟩
 · exact⟨3412,2997,33176,2,by decide+kernel⟩
 · exact⟨6824,2761,82761,4,by decide+kernel⟩
 · exact⟨4901,0,70613,3,by decide+kernel⟩
 · exact⟨14703,0,312281,11,by decide+kernel⟩
theorem nv6i:Triad18.Profile 132145 7 3415 4349 1118 15467 2159983090:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨4533,0,10934,1,by decide+kernel⟩
 · exact⟨2236,4349,35528,2,by decide+kernel⟩
 · exact⟨24533,22802,362802,17,by decide+kernel⟩
 · exact⟨4066,1401,77939,3,by decide+kernel⟩
 · exact⟨6708,3169,185600,6,by decide+kernel⟩
 · exact⟨15467,0,420934,13,by decide+kernel⟩
theorem nv6j:Triad18.Profile 132145 7 3789 3193 1509 14703 2129026914:=by
 refine⟨by decide,by decide,?_⟩
 intro d h₁ h₂
 interval_cases d
 · exact⟨4703,297,10000,1,by decide+kernel⟩
 · exact⟨3018,3193,33964,2,by decide+kernel⟩
 · exact⟨1509,1035,21034,1,by decide+kernel⟩
 · exact⟨4901,0,70393,3,by decide+kernel⟩
 · exact⟨14703,0,310092,11,by decide+kernel⟩
 · exact⟨1131,0,32638,1,by decide+kernel⟩
end Aster71.Contact.FluxFive18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 65000
noncomputable section
namespace Aster71.Contact.FluxFive18
open Disc18 Swell High18 Reach18 DiscDone18 DiscMark18 Biv
private def na6f:Row:=⟨12000,5640,11464,2760,640824359429778,30293387608269,404675193412822⟩
private theorem nr8t(L h S U:ℕ)(hl:1189305≤L)(hr:L≤2098951)
  (hd:132145≤h)(hu:U≤262144)(hm:14703*h+2129026914<10000*U+14703*132145)
  (hs:10000*S+21261262931≤15467*L+20362761630):
  na6f.financed 9 5 h L S U:=by
 apply funded Dp Dp
 · simp only[na6f,Row.budget];omega
 · simp only[na6f,Row.budget];omega
 · simp only[na6f,Row.budget]
   rw[show 12000-9=(11991:ℕ) by decide,show 5640-5=(5635:ℕ) by decide]
   rw[show massFast 12000 5640=47011562230551 by decide+kernel,
     show massFast 11991 5635=46853315347180 by decide+kernel,
     show degFast 12000 5640=340763748523583745 by decide+kernel,
     show degFast 11991 5635=339354354771152305 by decide+kernel]
   omega
private theorem nB5u:Ticket 9 38000 2 1189305 2098951:=
 ⟨3789,3193,1509,14703,2129026914,7,nv6j,by decide,by decide,
  Or.inr ⟨3415,4349,1118,15467,2159983090,7,nv6i,by decide,by decide,by decide,
   na6f,by decide+kernel,nr8t⟩,
  ⟨3200,1344,2377,117781138599,1084616222295⟩,by decide+kernel⟩
private def na6g:Row:=⟨12000,4920,10129,1320,343378866210802,21606163980708,143043217947485⟩
private theorem nr8u(L h S U:ℕ)(hl:1189305≤L)(hr:L≤2098951)
  (hd:132145≤h)(hu:U≤262144)(hm:14703*h+2123491342<10000*U+14703*132145)
  (hs:10000*S+20826518360≤14872*L+20824016268):
  na6g.financed 9 5 h L S U:=by
 apply funded Dp Dp
 · simp only[na6g,Row.budget];omega
 · simp only[na6g,Row.budget];omega
 · simp only[na6g,Row.budget]
   rw[show 12000-9=(11991:ℕ) by decide,show 4920-5=(4915:ℕ) by decide]
   rw[show massFast 12000 4920=32310302647851 by decide+kernel,
     show massFast 11991 4915=32189793307540 by decide+kernel,
     show degFast 12000 4920=229246944961454035 by decide+kernel,
     show degFast 11991 4915=228211572767564715 by decide+kernel]
   omega
private theorem nB5v:Ticket 9 38000 3 1189305 2098951:=
 ⟨3591,2997,1706,14703,2123491342,6,nv6d,by decide,by decide,
  Or.inr ⟨2897,2641,2231,14872,2159949378,6,nv6c,by decide,by decide,by decide,
   na6g,by decide+kernel,nr8u⟩,
  ⟨7000,2870,5194,2532485017262,23883394168065⟩,by decide+kernel⟩
private theorem nB5w:Ticket 9 38000 4 1189305 2098951:=
 ⟨2863,2853,2142,14995,2159940000,5,nv59,by decide,by decide,
  Or.inl Dp,
  ⟨3200,992,2377,51729522602,696159712689⟩,by decide+kernel⟩
private theorem nB5x:Ticket 9 38000 5 1189305 2098951:=
 ⟨1504,3872,2312,16184,2227277720,4,nv57,by decide,by decide,
  Or.inl Dp,
  ⟨3200,1536,2377,165998427979,1316103341101⟩,by decide+kernel⟩
end Aster71.Contact.FluxFive18
namespace Aster71.Swell.Flux18
open Reach18 Contact Contact.FluxFive18
private theorem npe8:High 9 5 38000000000000000 2098951:=by
 refine⟨by decide,by decide+kernel,[⟨10781,6780,10880,240,2099234,748863445669531⟩,⟨10049,6343,10146,224,2102421,569755124167426⟩,⟨8903,5645,9003,199,2113282,355012291865760⟩,⟨9984,6347,10131,224,2138956,567898427859369⟩,⟨10576,6811,10825,240,2170978,744538856125941⟩,⟨10331,6722,10676,237,2223465,703656286821505⟩,⟨10093,6744,10393,222,2291388,691406457485451⟩,⟨7949,5492,8372,180,2407602,295075601020475⟩,⟨8807,6253,7258,51,2496130,478229848121963⟩],?_⟩
 decide+kernel
theorem nc7T:Bound18 9 5 38000:=by
 apply settle_marked npe8 Dp Dp
 intro n hn hn'
 interval_cases n
 · exact nB5u.full
 · exact nB5v.full
 · exact nB5w.full
 · exact nB5x.full
end Aster71.Swell.Flux18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
namespace Aster71.Contact.DiscDone18
open High18 Swell.Reach18 DiscMark18 Aster71.Biv Swell Tests Census Koala73.Slices Koala73.Slices.Orbit
theorem no65:High 10 6 54600000000000000 2369367:=by
 refine⟨by decide,by decide+kernel,[⟨6702,4080,6745,131,2375372,120176204807272⟩,⟨5673,3458,5718,111,2390085,62028203830830⟩,⟨6582,4067,6667,130,2418885,116319774018394⟩,⟨4617,2891,4710,92,2468866,29261833849955⟩,⟨6249,3979,6364,120,2524803,103763795042633⟩,⟨5362,3491,5543,105,2659489,60263968500478⟩,⟨6469,4233,6675,118,2852720,134836558185545⟩],?_⟩
 decide+kernel
theorem ten_first:Checked 8 46 54 154 21599400:=by
 refine⟨⟨by decide,by decide,?_⟩,by decide,by decide⟩
 intro d hd hn
 interval_cases d
 · exact⟨46,0,108,1,by decide+kernel⟩
 · exact⟨38,116,924,5,by decide+kernel⟩
 · exact⟨246,224,3624,17,by decide+kernel⟩
 · exact⟨14,4,256,1,by decide+kernel⟩
 · exact⟨146,66,4004,13,by decide+kernel⟩
 · exact⟨154,0,4208,13,by decide+kernel⟩
 · exact⟨44,10,1984,5,by decide+kernel⟩
theorem ten_second:Checked 8 52 48 148 21175000:=by
 refine⟨⟨by decide,by decide,?_⟩,by decide,by decide⟩
 intro d hd hn
 interval_cases d
 · exact⟨48,2,100,1,by decide+kernel⟩
 · exact⟨56,92,888,5,by decide+kernel⟩
 · exact⟨252,188,3588,17,by decide+kernel⟩
 · exact⟨148,0,2108,9,by decide+kernel⟩
 · exact⟨152,42,3848,13,by decide+kernel⟩
 · exact⟨148,0,4196,13,by decide+kernel⟩
 · exact⟨148,0,5408,15,by decide+kernel⟩
def na6h:DiscMark18.Row:=⟨12000,4680,10334,1800,412532088679571,18144274826884,206393346931586⟩
theorem nt7k:na6h.test 10 6 54600000000000000 1=true:=by decide+kernel
def na6i:DiscMark18.Row:=⟨12000,4920,13263,4680,853043090817961,20864747858080,628352908317359⟩
theorem nt7l:na6i.test 10 6 54600000000000000 1=true:=by decide+kernel
theorem ni7b:Charged 10 54600 2369367 (sixBar 10 46 54 154 21599400) 52 48 148 21175000:=by
 intro L S h U hlo hhi hd hu hex hs
 simp only[sixBar,AffineBar.Pays] at hs
 by_cases cut:h≤142000
 ·
  refine⟨na6h,nt7k,?_⟩
  apply funded Dp Dp
  · simp only[na6h,Row.budget];omega
  · simp only[na6h,Row.budget];omega
  · simp only[na6h,Row.budget]
    rw[show 12000-10=(11990:ℕ) by decide,show 4680-6=(4674:ℕ) by decide]
    rw[show massFast 12000 4680=28125814335751 by decide+kernel,
      show massFast 11990 4674=27997247431920 by decide+kernel,
      show degFast 12000 4680=198106227933212665 by decide+kernel,
      show degFast 11990 4674=197023656828728665 by decide+kernel]
    omega
 ·
  refine⟨na6i,nt7l,?_⟩
  apply funded Dp Dp
  · simp only[na6i,Row.budget];omega
  · simp only[na6i,Row.budget];omega
  · simp only[na6i,Row.budget]
    rw[show 12000-10=(11990:ℕ) by decide,show 4920-6=(4914:ℕ) by decide]
    rw[show massFast 12000 4920=32310302647851 by decide+kernel,
      show massFast 11990 4914=32168374175280 by decide+kernel,
      show degFast 12000 4920=229246944961454035 by decide+kernel,
      show degFast 11990 4914=228036629547622035 by decide+kernel]
    omega
theorem nc7x:Bound18 10 6 54600:=
 six_quote no65 Dp Dp Dp ten_first Dp ten_second
  ni7b ⟨17000,7310,12606,99921804151320,1063367426569242⟩ (by decide+kernel)
end Aster71.Contact.DiscDone18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.Dale18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(9,5,38000),(10,6,54600),(10,7,54950),(11,7,54950),(12,7,54950),(13,7,54950)]
theorem settled:Settled18 prices:=
 naa1 Flux18.nc7T (
  naa1 DiscDone18.nc7x (
  naa1 FluxSeven18.na7i (
  naa1 FluxSeven18.na7j (
  naa1 FluxSeven18.na7k (
  naa1 FluxSeven18.na7l (nae2))))))
end Aster71.Swell.Dale18
end
