import ProximityPrize.SubmissionBinaryLower.LinearFacts68
import Mathlib.Tactic

set_option linter.all false

section UnitFrame53Part5
open ProximityPrize.SubmissionBinaryLower.IntSum67
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_5 {k l s a d o Z i b R H T v g e m C:ℤ}
  (y:0 ≤ i)
  (B:0≤b)
  (t:0 ≤ i-b)
  (w:0 ≤ -i+e)
  (a3:0≤1-e)
  (c:0≤H)
  (a0:0≤1-i-H)
  (a8:0 ≤ -2*d+o)
  (a9:0≤1+2*d-o)
  (a4:0≤g)
  (W:0 ≤ -a-2*d+3*o+i)
  (a1:0≤Z)
  (h:0≤1-Z)
  (a2:0≤a-Z)
  (a5:0 ≤ m)
  (p:0≤k+2*i-m)
  (u:0≤k+3*i+T)
  (G:0≤1+4*R-e+C)
  (P:0≤1+4*T+C)
  (a6:0 ≤ -l+2*s-o)
  (z:0≤2*a+2*i+4*R+m)
  (a7:0≤k+2*i)
  (b0:0 ≤ -d+o-Z+i)
  (b1:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (x:0≤6*k+3*a-Z+20*i-2*b+4*v)
  (b2:0≤12*k-l-6*s+4*a-o-Z+40*i-3*b+4*v)
  (b3:0≤6*k+4*a+2*d-4*Z+22*i-2*b+4*v)
  (b4:0≤9*k-4*s+3*a+d-Z+30*i-2*b+4*v)
  (q:0≤1-R-T+v)
  (D:0≤k+l-o+4*H-2*g∨0≤k-2*a-4*R+4*H)
  (r:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (J:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (L:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (N:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (I:0 ≤ -2-v∨0≤v)
  (K:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (O:0 ≤ -1-d∨0≤d)
  (n:0 ≤ -2+2*R-v∨0 ≤ -2*R+v)
  (Q:0 ≤ -d+R∨0 ≤ -1+d-R)
  (E:0≤2-k∨0 ≤ -4+k)
  (A:0 ≤ -k∨0 ≤ -2+k)
  (S:0 ≤ -k+a-Z∨0 ≤ -2+k-a+Z)
  (U:0 ≤ -k-2*R∨0 ≤ -2+k+2*R)
  (j:0 ≤ -3-R-T∨0≤1+R+T∨0 ≤ -R-T+v)
  (f:0 ≤ -i∨0 ≤ -1+i)
  (V:0 ≤ -k-2*i∨0 ≤ -2+k+2*i)
  (M:0 ≤ -7-R-T∨0≤5+R+T∨0 ≤ -R-T+v)
  (F:0 ≤ -H∨0 ≤ -1+H) :
  0≤6*k+2*a-Z+20*i-b+3*H+4*v:=by
 by_contra! hneg
 have hc:6*k+2*a-Z+20*i-b+3*H+4*v ≤ -1:=by clear * - hneg; omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf Z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf R)) (.branch 11 (.leaf H) (.leaf T))) (.branch 14 (.branch 13 (.leaf v) (.leaf g)) (.branch 15 (.leaf e) (.branch 16 (.leaf m) (.leaf C))))))
  (.branch 25 (.branch 12 (.branch 6 (.branch 3 (.branch 1 row68_6 (.branch 2 row68_27 row68_69)) (.branch 4 row68_133 (.branch 5 row68_140 row68_380))) (.branch 9 (.branch 7 row68_381 (.branch 8 row68_2 row68_3)) (.branch 10 row68_166 (.branch 11 row68_33 row68_18)))) (.branch 18 (.branch 15 (.branch 13 row68_5 (.branch 14 row68_4 row68_65)) (.branch 16 row68_141 (.branch 17 row68_382 row68_517))) (.branch 21 (.branch 19 row68_305 (.branch 20 row68_35 row68_383)) (.branch 23 (.branch 22 row68_94 row68_80) (.branch 24 row68_60 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 3 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 12)))))))))) (.branch 37 (.branch 31 (.branch 28 (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.add (.sub (.sub (.mulL 12 (.var 0)) (.var 1)) (.mulL 6 (.var 2))) (.mulL 4 (.var 3))) (.var 5)) (.var 6)) (.mulL 40 (.var 7))) (.mulL 3 (.var 8))) (.mulL 4 (.var 12))))) (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.mulL 6 (.var 0)) (.mulL 4 (.var 3))) (.mulL 2 (.var 4))) (.mulL 4 (.var 6))) (.mulL 22 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 12))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 9 (.var 0)) (.mulL 4 (.var 2))) (.mulL 3 (.var 3))) (.var 4)) (.var 6)) (.mulL 30 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 12))))))) (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 9)) (.var 11)) (.var 12)))) (.branch 30 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.add (.var 0) (.var 1)) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 13)))) (.le (.num 0) (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 9))) (.mulL 4 (.var 10)))))) row68_441))) (.branch 34 (.branch 32 row68_188 (.branch 33 row68_279 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 7)) (.var 14)) (.var 15))) (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 7)) (.var 14)) (.var 15))))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.var 12))) (.le (.num 0) (.var 12)))) (.branch 36 row68_142 row68_45)))) (.branch 43 (.branch 40 (.branch 38 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.num 2)) (.mulL 2 (.var 9))) (.var 12))) (.le (.num 0) (.add (.mulL (-2) (.var 9)) (.var 12))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 4)) (.var 9))) (.le (.num 0) (.sub (.add (.neg (.num 1)) (.var 4)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.sub (.num 2) (.var 0))) (.le (.num 0) (.add (.neg (.num 4)) (.var 0))))))) (.branch 41 row68_177 (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.var 0)) (.var 3)) (.var 6))) (.le (.num 0) (.add (.sub (.add (.neg (.num 2)) (.var 0)) (.var 3)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.mulL 2 (.var 9)))) (.le (.num 0) (.add (.add (.neg (.num 2)) (.var 0)) (.mulL 2 (.var 9))))))))) (.branch 46 (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.num 3)) (.var 9)) (.var 11))) (.alt (.le (.num 0) (.add (.add (.num 1) (.var 9)) (.var 11))) (.le (.num 0) (.add (.sub (.neg (.var 9)) (.var 11)) (.var 12)))))) (.branch 45 row68_63 row68_122)) (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.num 7)) (.var 9)) (.var 11))) (.alt (.le (.num 0) (.add (.add (.num 5) (.var 9)) (.var 11))) (.le (.num 0) (.add (.sub (.neg (.var 9)) (.var 11)) (.var 12)))))) row68_442) (.branch 49 (.leaf (.lt (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 10))) (.mulL 4 (.var 12))) (.num 0))) (.leaf (.le (.add (.add (.sub (.add (.sub (.add (.mulL 6 (.var 0)) (.mulL 2 (.var 3))) (.var 6)) (.mulL 20 (.var 7))) (.var 8)) (.mulL 3 (.var 10))) (.mulL 4 (.var 12))) (.neg (.num 1))))))))))
  (.step 34 (.step 36 (.sum 5 9 862463715351312428307138172604488) (.step 38 (.sum 25 11 1087330550028720824868409065133178959568989612108) (.step 37 (.step 39 (.step 43 (.step 33 (.step 30 (.sum 12 11 143333048021048890782483134954248064717417558) (.step 30 (.step 35 (.step 44 (.sum 45 9 55985195600854933297973920443765844944984) (.step 45 (.sum 9 9 143565856122284567557586069698132058) (.sum 7 12 7310775347155129329928453845342571114032668360))) (.step 44 (.sum 9 10 875845845556563052665270016419394423896) (.step 32 (.sum 17 11 9901758736472986335901520297447275378691520600) (.step 32 (.sum 5 9 819207613239661808809710463602774) (.sum 19 13 11397880218753331240874878429194899703793236087974267992))))) (.sum 18 13 5957165896726536288315993654626317507504667015152718934))) (.step 44 (.sum 4 9 144704096010682550448846583162968) (.sum 7 11 1020614439358005507116504261056881627709528))) (.step 43 (.step 29 (.sum 302 15 7251030227520674749617409889171244392025640875153681167104479132363232059905971286) (.sum 21 10 14885726155660299495499503769494151956564054)) (.sum 13 10 64312465177353757486644385682535930136662))) (.step 41 (.sum 45 11 388228053219677538305109309957518701271622906998866) (.step 42 (.step 46 (.sum 33 11 15474145578325798980158235821536354024458996570204) (.step 46 (.sum 16 11 2546439128762119879063154414958467862268022876) (.sum 5 10 4416780418633569680651989098383681628))) (.sum 9 8 16098640524076821998992211241044)))) (.step 40 (.step 31 (.step 44 (.step 43 (.sum 18 13 2807971299464364203810303998544600168946030131384185944) (.step 43 (.step 29 (.step 47 (.sum 563 13 39602812892342855259616404196910708220274009666488936447196305930232422494) (.sum 10 9 468442889944037899583607417749738590)) (.step 47 (.sum 39 12 1134982251467352875863573950873709014618687092108415070) (.sum 10 9 468442889944037899583607417749738590))) (.sum 18 13 2807971299464364203810303998544599852009166985122837592))) (.sum 7 11 653940473876366715505578478715574310937688)) (.sum 15 12 32001886313197065102358218593599006643113428082768)) (.step 30 (.sum 16 10 155422310105089973889292640584325856925776) (.step 30 (.sum 6 12 860378312583396442543753891425478959692182608) (.sum 8 12 20371295465261874786200631034307772436049381456))))))) (.sum 9 7 1745274238002076586021784256))
  ⟨⟨⟨⟨⟨y,⟨B,t⟩⟩,⟨w,⟨a3,c⟩⟩⟩,⟨⟨a0,⟨a8,a9⟩⟩,⟨a4,⟨W,a1⟩⟩⟩⟩,⟨⟨⟨h,⟨a2,a5⟩⟩,⟨p,⟨u,G⟩⟩⟩,⟨⟨P,⟨a6,z⟩⟩,⟨⟨a7,b0⟩,⟨b1,x⟩⟩⟩⟩⟩,⟨⟨⟨⟨b2,⟨b3,b4⟩⟩,⟨q,⟨D,r⟩⟩⟩,⟨⟨J,⟨L,N⟩⟩,⟨I,⟨K,O⟩⟩⟩⟩,⟨⟨⟨n,⟨Q,E⟩⟩,⟨A,⟨S,U⟩⟩⟩,⟨⟨j,⟨f,V⟩⟩,⟨⟨M,F⟩,⟨hneg,hc⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame53Part5

section UnitFrame53Part16
open ProximityPrize.SubmissionBinaryLower.IntSum67
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 4200000 in
theorem companionFrame53_16 {k l s a d o Z i b t R H T v g e m C V:ℤ}
  (a9:0 ≤ i)
  (c:0 ≤ i-b)
  (A:0 ≤ -i+e)
  (a5:0≤1-e)
  (b0:0≤H)
  (b1:0≤1-i-H)
  (b2:0 ≤ -2*d+o)
  (L:0≤1+2*d-o)
  (I:0≤g)
  (B:0 ≤ -a-2*d+3*o+i)
  (E:0≤Z)
  (S:0≤2*o+4*g-m)
  (n:0≤k+2*i-m)
  (x:0≤t)
  (u:0≤k+3*i+T)
  (a0:0≤1+4*R-e+C)
  (P:0≤1+4*T+C)
  (f:0 ≤ -l+2*s-o)
  (M:0≤2*a+2*i+4*R+m)
  (O:0≤k+2*i)
  (b3:0≤1+2*d+i)
  (a7:0≤a+i+2*R+m)
  (N:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (a8:0≤k-2*s+a+2*d-Z+6*i-2*b+4*t+2*v)
  (y:0≤7*k-4*l-2*s+2*a+4*d-3*o+25*i-3*b+4*t+2*v)
  (z:0≤1+t+v-g)
  (p:0≤2-R-T+2*V)
  (h:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (D:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (Q:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (r:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (F:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (q:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (J:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (j:0 ≤ -2+T-V∨0 ≤ -T+V)
  (w:0 ≤ -i∨0 ≤ -1+i)
  (K:0 ≤ -1-d∨0≤d)
  (a1:0 ≤ -1-o∨0≤o)
  (a6:0 ≤ -v∨0 ≤ -2+v)
  (a2:0 ≤ -o∨0 ≤ -1+o)
  (U:0 ≤ -1-i-R∨0 ≤ i+R)
  (a3:0≤d-o∨0 ≤ -1-d+o)
  (G:0 ≤ -1+t-g∨0 ≤ -1-t+g∨0≤t+v-g)
  (W:0≤2-R+T∨0 ≤ -6+R-T∨0 ≤ -R-T+2*V)
  (a4:0≤1-s∨0 ≤ -2+s) :
  0≤5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V:=by
 by_contra! hneg
 have hc:5*k-3*l+a+2*d-2*o+18*i-2*b+2*t+v+V ≤ -1:=by clear * - hneg; omega
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf Z) (.branch 8 (.leaf i) (.leaf b))))) (.branch 14 (.branch 11 (.branch 10 (.leaf t) (.leaf R)) (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v)))) (.branch 16 (.branch 15 (.leaf g) (.leaf e)) (.branch 17 (.leaf m) (.branch 18 (.leaf C) (.leaf V))))))
  (.branch 23 (.branch 11 (.branch 5 (.branch 2 (.branch 1 row68_6 row68_69) (.branch 3 row68_11 (.branch 4 row68_25 row68_7))) (.branch 8 (.branch 6 row68_9 (.branch 7 row68_2 row68_3)) (.branch 9 row68_26 (.branch 10 row68_33 row68_18)))) (.branch 17 (.branch 14 (.branch 12 row68_13 (.branch 13 row68_10 row68_0)) (.branch 15 row68_1 (.branch 16 row68_36 row68_20))) (.branch 20 (.branch 18 row68_35 (.branch 19 row68_19 row68_94)) (.branch 21 row68_178 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.var 3) (.var 7)) (.mulL 2 (.var 10))) (.var 16)))) row68_60))))) (.branch 35 (.branch 29 (.branch 26 (.branch 24 row68_384 (.branch 25 row68_518 row68_58)) (.branch 27 (.leaf (.le (.num 0) (.add (.sub (.sub (.num 2) (.var 10)) (.var 12)) (.mulL 2 (.var 18))))) (.branch 28 row68_205 row68_108))) (.branch 32 (.branch 30 row68_123 (.branch 31 row68_258 row68_47)) (.branch 33 row68_95 (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 10))) (.mulL 2 (.var 14)))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 14))) (.mulL 2 (.var 15))) (.var 16))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.num 2)) (.var 12)) (.var 18))) (.le (.num 0) (.add (.neg (.var 12)) (.var 18))))))))) (.branch 41 (.branch 38 (.branch 36 row68_63 (.branch 37 row68_45 row68_443)) (.branch 39 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 2)) (.var 13))))) (.branch 40 row68_385 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.num 1)) (.var 7)) (.var 10))) (.le (.num 0) (.add (.var 7) (.var 10)))))))) (.branch 44 (.branch 42 (.leaf (.alt (.le (.num 0) (.sub (.var 4) (.var 5))) (.le (.num 0) (.add (.sub (.neg (.num 1)) (.var 4)) (.var 5))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.add (.neg (.num 1)) (.var 9)) (.var 14))) (.alt (.le (.num 0) (.add (.sub (.neg (.num 1)) (.var 9)) (.var 14))) (.le (.num 0) (.sub (.add (.var 9) (.var 13)) (.var 14)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.num 2) (.var 10)) (.var 12))) (.alt (.le (.num 0) (.sub (.add (.neg (.num 6)) (.var 10)) (.var 12))) (.le (.num 0) (.add (.sub (.neg (.var 10)) (.var 12)) (.mulL 2 (.var 18))))))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 2))) (.le (.num 0) (.add (.neg (.num 2)) (.var 2))))) (.branch 46 (.leaf (.lt (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 2 (.var 4))) (.mulL 2 (.var 5))) (.mulL 18 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 9))) (.var 13)) (.var 18)) (.num 0))) (.leaf (.le (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 5 (.var 0)) (.mulL 3 (.var 1))) (.var 3)) (.mulL 2 (.var 4))) (.mulL 2 (.var 5))) (.mulL 18 (.var 7))) (.mulL 2 (.var 8))) (.mulL 2 (.var 9))) (.var 13)) (.var 18)) (.neg (.num 1))))))))))
  (.step 34 (.step 27 (.step 42 (.sum 149 18 819022072370376815395252766739590896990088496690558160996099744434729396151402023362839162560) (.step 42 (.sum 149 18 819022072370376815395252766739590896990088496690558160997055800699392522970975769466858352320) (.sum 149 18 819022072370376815395252760871994336865321626378168593468107131770862728924753343307945062080))) (.step 27 (.step 42 (.sum 285 19 24336745824010420579494868972294635464718285914494395840743841677516022330868809266292433887141221819074) (.step 42 (.sum 285 19 24336745824010420579494868972294635464718285914494395840743866049691757688532172978158257204096849339074) (.sum 285 19 24336745824010420579494868962256004751369259011130053806508880875236256220131832129630395823917290939074))) (.step 42 (.sum 149 19 124963111713982612985746086138059820699159532440028743585956252693604879619301564538789670595309248) (.step 42 (.sum 149 19 124963111713982612985746086138059820699159532440028743586070579200766937864840076832840007524527808) (.sum 149 19 124963111713982612985746085242805407909517618054602315993044580189259644544960176847476825665547968))))) (.step 27 (.sum 40 17 1656817568212155859831053028643471220126619466737679102868768439686353227794114) (.step 32 (.sum 247 15 1108051721329746698900555467812785587781493484228389478030059310897682575449751232) (.step 27 (.step 32 (.sum 31 18 648858743199723267413132547685524411412132071220644356414204620368292206150554304) (.step 31 (.step 28 (.sum 37 13 311604248921482374329459683425584901881892137049982112922306) (.step 42 (.step 29 (.sum 47 14 356039232368793866962933972929941970863631486111517258770656858818) (.step 33 (.sum 5 11 22508429409607453621084681096730885276354) (.sum 94 17 2100668856542142061573834780175838156345019555180053751197009390887778785272360110786))) (.step 38 (.step 29 (.sum 47 14 356039232368793866962933972929941970863631486111517258770656858818) (.step 42 (.step 43 (.sum 21 17 14506327374705341330513852993178290073585570495307786563537470141088201422) (.step 43 (.step 33 (.sum 9 12 115773618964382678281669680169177433915089365698) (.sum 139 17 4033193261715990012929816263362568889190377184736385395284341204216891779564701106418368)) (.sum 49 18 1391263504286297477370432238679750170949154364312616953836979092504848391421628933826))) (.step 33 (.sum 5 11 22510905293464102154277445798795525276354) (.sum 94 17 2100676366849119315868580494025056995259300913851417314340787686701599607621430577858)))) (.sum 49 18 1391263488407947276645139631224589618593378333765042326824428484070041564549466711746)))) (.step 31 (.sum 45 16 411183493158602368105881513140879617500568061955778196161095636570436824768) (.step 33 (.sum 15 17 46943408297819058064497851786762752643569983041712540410172264137722560) (.sum 19 15 14569044042485220574051177267213799750436581760010703362776479424))))) (.step 42 (.sum 12 18 19637248173789161971225729982629412370563062227416687554614785413109569218) (.step 42 (.sum 12 18 19637248173789161971225729982629412370563235587552282504506591196305741506) (.sum 12 18 19637248173789161672680902841375297257232555845358027788076834068214634178)))))))
  ⟨⟨⟨⟨⟨a9,c⟩,⟨A,⟨a5,b0⟩⟩⟩,⟨⟨b1,⟨b2,L⟩⟩,⟨I,⟨B,E⟩⟩⟩⟩,⟨⟨⟨S,⟨n,x⟩⟩,⟨u,⟨a0,P⟩⟩⟩,⟨⟨f,⟨M,O⟩⟩,⟨b3,⟨a7,N⟩⟩⟩⟩⟩,⟨⟨⟨⟨a8,⟨y,z⟩⟩,⟨p,⟨h,D⟩⟩⟩,⟨⟨Q,⟨r,F⟩⟩,⟨q,⟨J,j⟩⟩⟩⟩,⟨⟨⟨w,⟨K,a1⟩⟩,⟨a6,⟨a2,U⟩⟩⟩,⟨⟨a3,⟨G,W⟩⟩,⟨a4,⟨hneg,hc⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame53Part16
