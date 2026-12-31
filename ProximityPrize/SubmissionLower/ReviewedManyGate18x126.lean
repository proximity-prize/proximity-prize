import ProximityPrize.SubmissionLower.Certified18x11
import ProximityPrize.SubmissionLower.Certified18x28
import ProximityPrize.SubmissionLower.Schedule18
import ProximityPrize.SubmissionLower.ManyGate18x132
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nuE9:account.fee 2 5 236 103 21864:=
 stableAccount.verified (p:=0) (b:=2) (u:=5) (a:=236) (w:=103) (q:=21864) Kq
theorem nuF0:account.fee 2 6 211 92 54600:=
 stableAccount.verified (p:=0) (b:=2) (u:=6) (a:=211) (w:=92) (q:=54600) Kq
theorem nuJ1:account.fee 3 5 236 103 21864:=
 stableAccount.verified (p:=0) (b:=3) (u:=5) (a:=236) (w:=103) (q:=21864) Kq
theorem nuJ2:account.fee 3 6 211 92 54600:=
 stableAccount.verified (p:=0) (b:=3) (u:=6) (a:=211) (w:=92) (q:=54600) Kq
theorem nuJ3:account.fee 3 7 199 87 54950:=
 stableAccount.verified (p:=0) (b:=3) (u:=7) (a:=199) (w:=87) (q:=54950) Kq
theorem nuJ4:account.fee 3 8 172 75 81200:=
 stableAccount.verified (p:=0) (b:=3) (u:=8) (a:=172) (w:=75) (q:=81200) Kq
theorem nuJ5:account.fee 3 9 140 61 95400:=
 stableAccount.verified (p:=0) (b:=3) (u:=9) (a:=140) (w:=61) (q:=95400) Kq
theorem nuJ9:account.fee 4 5 236 103 21865:=
 stableAccount.verified (p:=0) (b:=4) (u:=5) (a:=236) (w:=103) (q:=21865) Kq
theorem nuK0:account.fee 4 6 229 100 54600:=
 stableAccount.verified (p:=0) (b:=4) (u:=6) (a:=229) (w:=100) (q:=54600) Kq
theorem nuK1:account.fee 4 7 199 87 54950:=
 stableAccount.verified (p:=0) (b:=4) (u:=7) (a:=199) (w:=87) (q:=54950) Kq
theorem nuK2:account.fee 4 8 172 75 81200:=
 stableAccount.verified (p:=0) (b:=4) (u:=8) (a:=172) (w:=75) (q:=81200) Kq
theorem nuK3:account.fee 4 9 158 69 95400:=
 stableAccount.verified (p:=0) (b:=4) (u:=9) (a:=158) (w:=69) (q:=95400) Kq
theorem nuJ6:account.fee 4 10 117 51 106000:=
 stableAccount.verified (p:=0) (b:=4) (u:=10) (a:=117) (w:=51) (q:=106000) Kq
theorem nuJ7:account.fee 4 11 92 40 116600:=
 stableAccount.verified (p:=0) (b:=4) (u:=11) (a:=92) (w:=40) (q:=116600) Kq
theorem nuJ8:account.fee 4 12 71 31 127200:=
 stableAccount.verified (p:=0) (b:=4) (u:=12) (a:=71) (w:=31) (q:=127200) Kq
theorem nuK8:account.fee 5 5 250 109 35582:=
 stableAccount.verified (p:=0) (b:=5) (u:=5) (a:=250) (w:=109) (q:=35582) Kq
theorem nuK9:account.fee 5 6 229 100 54600:=
 stableAccount.verified (p:=0) (b:=5) (u:=6) (a:=229) (w:=100) (q:=54600) Kq
theorem nuL0:account.fee 5 7 199 87 54950:=
 stableAccount.verified (p:=0) (b:=5) (u:=7) (a:=199) (w:=87) (q:=54950) Kq
theorem nuL1:account.fee 5 8 176 77 81200:=
 stableAccount.verified (p:=0) (b:=5) (u:=8) (a:=176) (w:=77) (q:=81200) Kq
theorem nuL2:account.fee 5 9 158 69 95400:=
 stableAccount.verified (p:=0) (b:=5) (u:=9) (a:=158) (w:=69) (q:=95400) Kq
theorem nuK4:account.fee 5 10 131 57 106000:=
 stableAccount.verified (p:=0) (b:=5) (u:=10) (a:=131) (w:=57) (q:=106000) Kq
theorem nuK5:account.fee 5 11 110 48 116600:=
 stableAccount.verified (p:=0) (b:=5) (u:=11) (a:=110) (w:=48) (q:=116600) Kq
def neo1:List Claim:=[(2,5,236,103,21864),(2,6,211,92,54600),(3,5,236,103,21864),(3,6,211,92,54600),(3,7,199,87,54950),(3,8,172,75,81200),(3,9,140,61,95400),(4,5,236,103,21865),(4,6,229,100,54600),(4,7,199,87,54950),(4,8,172,75,81200),(4,9,158,69,95400),(4,10,117,51,106000),(4,11,92,40,116600),(4,12,71,31,127200),(5,5,250,109,35582),(5,6,229,100,54600),(5,7,199,87,54950),(5,8,176,77,81200),(5,9,158,69,95400),(5,10,131,57,106000),(5,11,110,48,116600)]
theorem nv64:Redeemed neo1:=
 earned nuE9 (earned nuF0 (earned nuJ1 (earned nuJ2 (earned nuJ3 (earned nuJ4 (earned nuJ5 (earned nuJ9 (earned nuK0 (earned nuK1 (earned nuK2 (earned nuK3 (earned nuJ6 (earned nuJ7 (earned nuJ8 (earned nuK8 (earned nuK9 (earned nuL0 (earned nuL1 (earned nuL2 (earned nuK4 (earned nuK5 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nuK6:account.fee 5 12 71 31 127200:=
 stableAccount.verified (p:=0) (b:=5) (u:=12) (a:=71) (w:=31) (q:=127200) Kq
theorem nuK7:account.fee 5 13 50 22 137800:=
 stableAccount.verified (p:=0) (b:=5) (u:=13) (a:=50) (w:=22) (q:=137800) Kq
theorem nuL8:account.fee 6 4 277 121 13719:=
 stableAccount.verified (p:=0) (b:=6) (u:=4) (a:=277) (w:=121) (q:=13719) Kq
theorem nuL9:account.fee 6 5 250 109 49299:=
 stableAccount.verified (p:=0) (b:=6) (u:=5) (a:=250) (w:=109) (q:=49299) Kq
theorem nuM0:account.fee 6 6 229 100 54600:=
 stableAccount.verified (p:=0) (b:=6) (u:=6) (a:=229) (w:=100) (q:=54600) Kq
theorem nuM1:account.fee 6 7 218 95 54950:=
 stableAccount.verified (p:=0) (b:=6) (u:=7) (a:=218) (w:=95) (q:=54950) Kq
theorem nuM2:account.fee 6 8 176 77 81200:=
 stableAccount.verified (p:=0) (b:=6) (u:=8) (a:=176) (w:=77) (q:=81200) Kq
theorem nuM3:account.fee 6 9 158 69 95400:=
 stableAccount.verified (p:=0) (b:=6) (u:=9) (a:=158) (w:=69) (q:=95400) Kq
theorem nuL3:account.fee 6 10 131 57 106000:=
 stableAccount.verified (p:=0) (b:=6) (u:=10) (a:=131) (w:=57) (q:=106000) Kq
theorem nuL4:account.fee 6 11 110 48 116600:=
 stableAccount.verified (p:=0) (b:=6) (u:=11) (a:=110) (w:=48) (q:=116600) Kq
theorem nuL5:account.fee 6 12 85 37 127200:=
 stableAccount.verified (p:=0) (b:=6) (u:=12) (a:=85) (w:=37) (q:=127200) Kq
theorem nuL6:account.fee 6 13 50 22 137800:=
 stableAccount.verified (p:=0) (b:=6) (u:=13) (a:=50) (w:=22) (q:=137800) Kq
theorem nuL7:account.fee 6 14 44 19 148400:=
 stableAccount.verified (p:=0) (b:=6) (u:=14) (a:=44) (w:=19) (q:=148400) Kq
theorem nuM9:account.fee 7 4 277 121 17149:=
 stableAccount.verified (p:=9164820469496325760396840297627139415423073696716451370455405002190143812849585293047794138228062243472277504) (b:=7) (u:=4) (a:=277) (w:=121) (q:=17149) Kq
theorem nuN0:account.fee 7 5 250 109 38000:=
 stableAccount.verified (p:=0) (b:=7) (u:=5) (a:=250) (w:=109) (q:=38000) Kq
theorem nuN1:account.fee 7 6 229 100 54600:=
 stableAccount.verified (p:=0) (b:=7) (u:=6) (a:=229) (w:=100) (q:=54600) Kq
theorem nuN2:account.fee 7 7 218 95 54950:=
 stableAccount.verified (p:=0) (b:=7) (u:=7) (a:=218) (w:=95) (q:=54950) Kq
theorem nuN3:account.fee 7 8 195 85 81200:=
 stableAccount.verified (p:=0) (b:=7) (u:=8) (a:=195) (w:=85) (q:=81200) Kq
theorem nuN4:account.fee 7 9 158 69 95400:=
 stableAccount.verified (p:=0) (b:=7) (u:=9) (a:=158) (w:=69) (q:=95400) Kq
theorem nuM4:account.fee 7 10 149 65 106000:=
 stableAccount.verified (p:=0) (b:=7) (u:=10) (a:=149) (w:=65) (q:=106000) Kq
theorem nuM5:account.fee 7 11 110 48 116600:=
 stableAccount.verified (p:=0) (b:=7) (u:=11) (a:=110) (w:=48) (q:=116600) Kq
theorem nuM6:account.fee 7 12 85 37 127200:=
 stableAccount.verified (p:=0) (b:=7) (u:=12) (a:=85) (w:=37) (q:=127200) Kq
def neo2:List Claim:=[(5,12,71,31,127200),(5,13,50,22,137800),(6,4,277,121,13719),(6,5,250,109,49299),(6,6,229,100,54600),(6,7,218,95,54950),(6,8,176,77,81200),(6,9,158,69,95400),(6,10,131,57,106000),(6,11,110,48,116600),(6,12,85,37,127200),(6,13,50,22,137800),(6,14,44,19,148400),(7,4,277,121,17149),(7,5,250,109,38000),(7,6,229,100,54600),(7,7,218,95,54950),(7,8,195,85,81200),(7,9,158,69,95400),(7,10,149,65,106000),(7,11,110,48,116600),(7,12,85,37,127200)]
theorem nv65:Redeemed neo2:=
 earned nuK6 (earned nuK7 (earned nuL8 (earned nuL9 (earned nuM0 (earned nuM1 (earned nuM2 (earned nuM3 (earned nuL3 (earned nuL4 (earned nuL5 (earned nuL6 (earned nuL7 (earned nuM9 (earned nuN0 (earned nuN1 (earned nuN2 (earned nuN3 (earned nuN4 (earned nuM4 (earned nuM5 (earned nuM6 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nuM7:account.fee 7 13 50 22 137800:=
 stableAccount.verified (p:=0) (b:=7) (u:=13) (a:=50) (w:=22) (q:=137800) Kq
theorem nuM8:account.fee 7 14 44 19 148400:=
 stableAccount.verified (p:=0) (b:=7) (u:=14) (a:=44) (w:=19) (q:=148400) Kq
theorem nuO0:account.fee 8 4 277 121 20578:=
 stableAccount.verified (p:=106575447317676751486700012518192389084821635087663533483197763294814796749511813848516490019567032154843651244032) (b:=8) (u:=4) (a:=277) (w:=121) (q:=20578) Kq
theorem nuO1:account.fee 8 5 258 113 38000:=
 stableAccount.verified (p:=0) (b:=8) (u:=5) (a:=258) (w:=113) (q:=38000) Kq
theorem nuO2:account.fee 8 6 243 106 54600:=
 stableAccount.verified (p:=0) (b:=8) (u:=6) (a:=243) (w:=106) (q:=54600) Kq
theorem nuO3:account.fee 8 7 218 95 54950:=
 stableAccount.verified (p:=0) (b:=8) (u:=7) (a:=218) (w:=95) (q:=54950) Kq
theorem nuO4:account.fee 8 8 195 85 81200:=
 stableAccount.verified (p:=0) (b:=8) (u:=8) (a:=195) (w:=85) (q:=81200) Kq
theorem nuO5:account.fee 8 9 163 71 95400:=
 stableAccount.verified (p:=0) (b:=8) (u:=9) (a:=163) (w:=71) (q:=95400) Kq
theorem nuN5:account.fee 8 10 149 65 106000:=
 stableAccount.verified (p:=0) (b:=8) (u:=10) (a:=149) (w:=65) (q:=106000) Kq
theorem nuN6:account.fee 8 11 124 54 116600:=
 stableAccount.verified (p:=0) (b:=8) (u:=11) (a:=124) (w:=54) (q:=116600) Kq
theorem nuN7:account.fee 8 12 85 37 127200:=
 stableAccount.verified (p:=0) (b:=8) (u:=12) (a:=85) (w:=37) (q:=127200) Kq
theorem nuN8:account.fee 8 13 69 30 137800:=
 stableAccount.verified (p:=0) (b:=8) (u:=13) (a:=69) (w:=30) (q:=137800) Kq
theorem nuN9:account.fee 8 14 25 11 148400:=
 stableAccount.verified (p:=0) (b:=8) (u:=14) (a:=25) (w:=11) (q:=148400) Kq
theorem nuP1:account.fee 9 4 273 119 24008:=
 stableAccount.verified (p:=101691061926042531612404463422934191952221960867828036218142080849034218479790531441456552915257654257125257379840) (b:=9) (u:=4) (a:=273) (w:=119) (q:=24008) Kq
theorem nuP2:account.fee 9 5 258 113 38000:=
 stableAccount.verified (p:=0) (b:=9) (u:=5) (a:=258) (w:=113) (q:=38000) Kq
theorem nuP3:account.fee 9 6 243 106 54600:=
 stableAccount.verified (p:=0) (b:=9) (u:=6) (a:=243) (w:=106) (q:=54600) Kq
theorem nuP4:account.fee 9 7 218 95 54950:=
 stableAccount.verified (p:=0) (b:=9) (u:=7) (a:=218) (w:=95) (q:=54950) Kq
theorem nuP5:account.fee 9 8 195 85 81200:=
 stableAccount.verified (p:=0) (b:=9) (u:=8) (a:=195) (w:=85) (q:=81200) Kq
theorem nuP6:account.fee 9 9 181 79 95400:=
 stableAccount.verified (p:=0) (b:=9) (u:=9) (a:=181) (w:=79) (q:=95400) Kq
theorem nuO6:account.fee 9 10 149 65 106000:=
 stableAccount.verified (p:=0) (b:=9) (u:=10) (a:=149) (w:=65) (q:=106000) Kq
theorem nuO7:account.fee 9 11 124 54 116600:=
 stableAccount.verified (p:=0) (b:=9) (u:=11) (a:=124) (w:=54) (q:=116600) Kq
theorem nuO8:account.fee 9 12 103 45 127200:=
 stableAccount.verified (p:=0) (b:=9) (u:=12) (a:=103) (w:=45) (q:=127200) Kq
def nep3:List Claim:=[(7,13,50,22,137800),(7,14,44,19,148400),(8,4,277,121,20578),(8,5,258,113,38000),(8,6,243,106,54600),(8,7,218,95,54950),(8,8,195,85,81200),(8,9,163,71,95400),(8,10,149,65,106000),(8,11,124,54,116600),(8,12,85,37,127200),(8,13,69,30,137800),(8,14,25,11,148400),(9,4,273,119,24008),(9,5,258,113,38000),(9,6,243,106,54600),(9,7,218,95,54950),(9,8,195,85,81200),(9,9,181,79,95400),(9,10,149,65,106000),(9,11,124,54,116600),(9,12,103,45,127200)]
theorem nv7g:Redeemed nep3:=
 earned nuM7 (earned nuM8 (earned nuO0 (earned nuO1 (earned nuO2 (earned nuO3 (earned nuO4 (earned nuO5 (earned nuN5 (earned nuN6 (earned nuN7 (earned nuN8 (earned nuN9 (earned nuP1 (earned nuP2 (earned nuP3 (earned nuP4 (earned nuP5 (earned nuP6 (earned nuO6 (earned nuO7 (earned nuO8 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nuO9:account.fee 9 13 69 30 137800:=
 stableAccount.verified (p:=0) (b:=9) (u:=13) (a:=69) (w:=30) (q:=137800) Kq
theorem nuP0:account.fee 9 14 44 19 148400:=
 stableAccount.verified (p:=0) (b:=9) (u:=14) (a:=44) (w:=19) (q:=148400) Kq
theorem pays10x4:account.fee 10 4 268 117 27438:=
 stableAccount.verified (p:=8268676244776341426405872743360829419024681854099624463448086697054249211953084378661171798655836189943136256) (b:=10) (u:=4) (a:=268) (w:=117) (q:=27438) Kq
theorem pays10x5:account.fee 10 5 262 115 38000:=
 stableAccount.verified (p:=5912639469481761443013092901843406038838085715243520063709342540429231422800339150429558064362994492841656320) (b:=10) (u:=5) (a:=262) (w:=115) (q:=38000) Kq
theorem pays10x6:account.fee 10 6 244 107 54600:=
 stableAccount.verified (p:=0) (b:=10) (u:=6) (a:=244) (w:=107) (q:=54600) Kq
theorem pays10x7:account.fee 10 7 231 101 54950:=
 stableAccount.verified (p:=0) (b:=10) (u:=7) (a:=231) (w:=101) (q:=54950) Kq
theorem pays10x8:account.fee 10 8 195 85 81200:=
 stableAccount.verified (p:=0) (b:=10) (u:=8) (a:=195) (w:=85) (q:=81200) Kq
theorem pays10x9:account.fee 10 9 181 79 95400:=
 stableAccount.verified (p:=0) (b:=10) (u:=9) (a:=181) (w:=79) (q:=95400) Kq
theorem pays10x10:account.fee 10 10 149 65 106000:=
 stableAccount.verified (p:=0) (b:=10) (u:=10) (a:=149) (w:=65) (q:=106000) Kq
theorem pays10x11:account.fee 10 11 124 54 116600:=
 stableAccount.verified (p:=0) (b:=10) (u:=11) (a:=124) (w:=54) (q:=116600) Kq
theorem pays10x12:account.fee 10 12 103 45 127200:=
 stableAccount.verified (p:=0) (b:=10) (u:=12) (a:=103) (w:=45) (q:=127200) Kq
theorem pays10x13:account.fee 10 13 82 36 137800:=
 stableAccount.verified (p:=0) (b:=10) (u:=13) (a:=82) (w:=36) (q:=137800) Kq
theorem pays10x14:account.fee 10 14 62 27 148400:=
 stableAccount.verified (p:=0) (b:=10) (u:=14) (a:=62) (w:=27) (q:=148400) Kq
theorem nul5:account.fee 11 4 263 115 30867:=
 stableAccount.verified (p:=0) (b:=11) (u:=4) (a:=263) (w:=115) (q:=30867) Kq
theorem nul6:account.fee 11 5 263 115 38000:=
 stableAccount.verified (p:=5617265571366321555394330864658006495240045073356636682067036104121155609626060076361317283032055477128134656) (b:=11) (u:=5) (a:=263) (w:=115) (q:=38000) Kq
theorem nul7:account.fee 11 6 251 110 54600:=
 stableAccount.verified (p:=160066467577908289497562708859543168311372414871031146944517973746924743070465942115567271936) (b:=11) (u:=6) (a:=251) (w:=110) (q:=54600) Kq
theorem nul8:account.fee 11 7 231 101 54950:=
 stableAccount.verified (p:=0) (b:=11) (u:=7) (a:=231) (w:=101) (q:=54950) Kq
theorem nul9:account.fee 11 8 213 93 81200:=
 stableAccount.verified (p:=0) (b:=11) (u:=8) (a:=213) (w:=93) (q:=81200) Kq
theorem num0:account.fee 11 9 181 79 95400:=
 stableAccount.verified (p:=0) (b:=11) (u:=9) (a:=181) (w:=79) (q:=95400) Kq
theorem nul0:account.fee 11 10 153 67 106000:=
 stableAccount.verified (p:=0) (b:=11) (u:=10) (a:=153) (w:=67) (q:=106000) Kq
theorem nul1:account.fee 11 11 142 62 116600:=
 stableAccount.verified (p:=0) (b:=11) (u:=11) (a:=142) (w:=62) (q:=116600) Kq
theorem nul2:account.fee 11 12 103 45 127200:=
 stableAccount.verified (p:=0) (b:=11) (u:=12) (a:=103) (w:=45) (q:=127200) Kq
def neq3:List Claim:=[(9,13,69,30,137800),(9,14,44,19,148400),(10,4,268,117,27438),(10,5,262,115,38000),(10,6,244,107,54600),(10,7,231,101,54950),(10,8,195,85,81200),(10,9,181,79,95400),(10,10,149,65,106000),(10,11,124,54,116600),(10,12,103,45,127200),(10,13,82,36,137800),(10,14,62,27,148400),(11,4,263,115,30867),(11,5,263,115,38000),(11,6,251,110,54600),(11,7,231,101,54950),(11,8,213,93,81200),(11,9,181,79,95400),(11,10,153,67,106000),(11,11,142,62,116600),(11,12,103,45,127200)]
theorem nv7q:Redeemed neq3:=
 earned nuO9 (earned nuP0 (earned pays10x4 (earned pays10x5 (earned pays10x6 (earned pays10x7 (earned pays10x8 (earned pays10x9 (earned pays10x10 (earned pays10x11 (earned pays10x12 (earned pays10x13 (earned pays10x14 (earned nul5 (earned nul6 (earned nul7 (earned nul8 (earned nul9 (earned num0 (earned nul0 (earned nul1 (earned nul2 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nt9Y:account.fee 29 14 131 57 179400:=
 stableAccount.verified (p:=0) (b:=29) (u:=14) (a:=131) (w:=57) (q:=179400) Kq
theorem paym30x14:account.fee 30 14 131 57 179400:=
 stableAccount.verified (p:=0) (b:=30) (u:=14) (a:=131) (w:=57) (q:=179400) Kq
theorem nub3:account.fee 33 14 131 57 179400:=
 stableAccount.verified (p:=0) (b:=33) (u:=14) (a:=131) (w:=57) (q:=179400) Kq
theorem nuc8:account.fee 35 14 131 57 179400:=
 stableAccount.verified (p:=0) (b:=35) (u:=14) (a:=131) (w:=57) (q:=179400) Kq
theorem nt9t:account.fee 26 12 172 75 138950:=
 stableAccount.verified (p:=0) (b:=26) (u:=12) (a:=172) (w:=75) (q:=138950) Kq
theorem nt8G:account.fee 21 10 195 85 108442:=
 stableAccount.verified (p:=0) (b:=21) (u:=10) (a:=195) (w:=85) (q:=108442) Kq
theorem nt8P:account.fee 22 10 195 85 119582:=
 stableAccount.verified (p:=0) (b:=22) (u:=10) (a:=195) (w:=85) (q:=119582) Kq
theorem nub4:account.fee 33 15 131 57 190000:=
 stableAccount.verified (p:=0) (b:=33) (u:=15) (a:=131) (w:=57) (q:=190000) Kq
theorem nt9k:account.fee 25 13 149 65 165200:=
 stableAccount.verified (p:=0) (b:=25) (u:=13) (a:=149) (w:=65) (q:=165200) Kq
theorem nt9u:account.fee 26 13 149 65 165200:=
 stableAccount.verified (p:=0) (b:=26) (u:=13) (a:=149) (w:=65) (q:=165200) Kq
theorem nt9E:account.fee 27 13 149 65 165200:=
 stableAccount.verified (p:=0) (b:=27) (u:=13) (a:=149) (w:=65) (q:=165200) Kq
theorem nt9N:account.fee 28 13 149 65 165200:=
 stableAccount.verified (p:=0) (b:=28) (u:=13) (a:=149) (w:=65) (q:=165200) Kq
theorem nt9X:account.fee 29 13 149 65 165200:=
 stableAccount.verified (p:=0) (b:=29) (u:=13) (a:=149) (w:=65) (q:=165200) Kq
theorem nt87:account.fee 24 10 188 82 122000:=
 stableAccount.verified (p:=0) (b:=24) (u:=10) (a:=188) (w:=82) (q:=122000) Kq
theorem nt9h:account.fee 25 10 188 82 122000:=
 stableAccount.verified (p:=0) (b:=25) (u:=10) (a:=188) (w:=82) (q:=122000) Kq
theorem nt9r:account.fee 26 10 188 82 122000:=
 stableAccount.verified (p:=0) (b:=26) (u:=10) (a:=188) (w:=82) (q:=122000) Kq
theorem nt89:account.fee 24 12 172 75 138950:=
 stableAccount.verified (p:=0) (b:=24) (u:=12) (a:=172) (w:=75) (q:=138950) Kq
theorem nt9j:account.fee 25 12 172 75 138950:=
 stableAccount.verified (p:=0) (b:=25) (u:=12) (a:=172) (w:=75) (q:=138950) Kq
theorem nuf0:account.fee 38 14 114 50 188527:=
 stableAccount.verified (p:=0) (b:=38) (u:=14) (a:=114) (w:=50) (q:=188527) Kq
theorem nt8X:account.fee 22 9 202 88 97314:=
 stableAccount.verified (p:=0) (b:=22) (u:=9) (a:=202) (w:=88) (q:=97314) Kq
theorem paym20x10:account.fee 20 10 195 85 106045:=
 stableAccount.verified (p:=0) (b:=20) (u:=10) (a:=195) (w:=85) (q:=106045) Kq
theorem nt8H:account.fee 21 11 183 80 138600:=
 stableAccount.verified (p:=0) (b:=21) (u:=11) (a:=183) (w:=80) (q:=138600) Kq
def neo9:List Claim:=[(29,14,131,57,179400),(30,14,131,57,179400),(33,14,131,57,179400),(35,14,131,57,179400),(26,12,172,75,138950),(21,10,195,85,108442),(22,10,195,85,119582),(33,15,131,57,190000),(25,13,149,65,165200),(26,13,149,65,165200),(27,13,149,65,165200),(28,13,149,65,165200),(29,13,149,65,165200),(24,10,188,82,122000),(25,10,188,82,122000),(26,10,188,82,122000),(24,12,172,75,138950),(25,12,172,75,138950),(38,14,114,50,188527),(22,9,202,88,97314),(20,10,195,85,106045),(21,11,183,80,138600)]
theorem nv7c:Redeemed neo9:=
 earned nt9Y (earned paym30x14 (earned nub3 (earned nuc8 (earned nt9t (earned nt8G (earned nt8P (earned nub4 (earned nt9k (earned nt9u (earned nt9E (earned nt9N (earned nt9X (earned nt87 (earned nt9h (earned nt9r (earned nt89 (earned nt9j (earned nuf0 (earned nt8X (earned paym20x10 (earned nt8H (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem nt8Q:account.fee 22 11 183 80 138600:=
 stableAccount.verified (p:=0) (b:=22) (u:=11) (a:=183) (w:=80) (q:=138600) Kq
theorem nt8Z:account.fee 23 11 183 80 138600:=
 stableAccount.verified (p:=0) (b:=23) (u:=11) (a:=183) (w:=80) (q:=138600) Kq
theorem nt88:account.fee 24 11 183 80 138600:=
 stableAccount.verified (p:=0) (b:=24) (u:=11) (a:=183) (w:=80) (q:=138600) Kq
theorem nt9i:account.fee 25 11 183 80 138600:=
 stableAccount.verified (p:=0) (b:=25) (u:=11) (a:=183) (w:=80) (q:=138600) Kq
theorem nt9w:account.fee 26 15 121 53 190000:=
 stableAccount.verified (p:=0) (b:=26) (u:=15) (a:=121) (w:=53) (q:=190000) Kq
theorem nt9G:account.fee 27 15 121 53 190000:=
 stableAccount.verified (p:=0) (b:=27) (u:=15) (a:=121) (w:=53) (q:=190000) Kq
theorem nud6:account.fee 36 14 114 50 179400:=
 stableAccount.verified (p:=0) (b:=36) (u:=14) (a:=114) (w:=50) (q:=179400) Kq
theorem nt8O:account.fee 21 9 202 88 93885:=
 stableAccount.verified (p:=0) (b:=21) (u:=9) (a:=202) (w:=88) (q:=93885) Kq
theorem nt9C:account.fee 27 11 167 73 138600:=
 stableAccount.verified (p:=0) (b:=27) (u:=11) (a:=167) (w:=73) (q:=138600) Kq
theorem nt86:account.fee 23 9 195 85 100744:=
 stableAccount.verified (p:=0) (b:=23) (u:=9) (a:=195) (w:=85) (q:=100744) Kq
theorem nt9D:account.fee 27 12 156 68 138950:=
 stableAccount.verified (p:=0) (b:=27) (u:=12) (a:=156) (w:=68) (q:=138950) Kq
theorem nt9M:account.fee 28 12 156 68 138950:=
 stableAccount.verified (p:=0) (b:=28) (u:=12) (a:=156) (w:=68) (q:=138950) Kq
theorem nt9W:account.fee 29 12 156 68 138950:=
 stableAccount.verified (p:=0) (b:=29) (u:=12) (a:=156) (w:=68) (q:=138950) Kq
theorem nt9P:account.fee 28 15 121 53 190000:=
 stableAccount.verified (p:=0) (b:=28) (u:=15) (a:=121) (w:=53) (q:=190000) Kq
theorem nt9Z:account.fee 29 15 121 53 190000:=
 stableAccount.verified (p:=0) (b:=29) (u:=15) (a:=121) (w:=53) (q:=190000) Kq
theorem paym30x15:account.fee 30 15 121 53 190000:=
 stableAccount.verified (p:=0) (b:=30) (u:=15) (a:=121) (w:=53) (q:=190000) Kq
theorem nt98:account.fee 31 15 121 53 190000:=
 stableAccount.verified (p:=0) (b:=31) (u:=15) (a:=121) (w:=53) (q:=190000) Kq
theorem nua6:account.fee 32 15 121 53 190000:=
 stableAccount.verified (p:=0) (b:=32) (u:=15) (a:=121) (w:=53) (q:=190000) Kq
theorem nt8Y:account.fee 23 10 188 82 133299:=
 stableAccount.verified (p:=0) (b:=23) (u:=10) (a:=188) (w:=82) (q:=133299) Kq
theorem nt8S:account.fee 22 13 140 61 165200:=
 stableAccount.verified (p:=0) (b:=22) (u:=13) (a:=140) (w:=61) (q:=165200) Kq
theorem nt81:account.fee 23 13 140 61 165200:=
 stableAccount.verified (p:=0) (b:=23) (u:=13) (a:=140) (w:=61) (q:=165200) Kq
theorem nt9a:account.fee 24 13 140 61 165200:=
 stableAccount.verified (p:=0) (b:=24) (u:=13) (a:=140) (w:=61) (q:=165200) Kq
def nep0:List Claim:=[(22,11,183,80,138600),(23,11,183,80,138600),(24,11,183,80,138600),(25,11,183,80,138600),(26,15,121,53,190000),(27,15,121,53,190000),(36,14,114,50,179400),(21,9,202,88,93885),(27,11,167,73,138600),(23,9,195,85,100744),(27,12,156,68,138950),(28,12,156,68,138950),(29,12,156,68,138950),(28,15,121,53,190000),(29,15,121,53,190000),(30,15,121,53,190000),(31,15,121,53,190000),(32,15,121,53,190000),(23,10,188,82,133299),(22,13,140,61,165200),(23,13,140,61,165200),(24,13,140,61,165200)]
theorem nv7d:Redeemed nep0:=
 earned nt8Q (earned nt8Z (earned nt88 (earned nt9i (earned nt9w (earned nt9G (earned nud6 (earned nt8O (earned nt9C (earned nt86 (earned nt9D (earned nt9M (earned nt9W (earned nt9P (earned nt9Z (earned paym30x15 (earned nt98 (earned nua6 (earned nt8Y (earned nt8S (earned nt81 (earned nt9a (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
theorem pays20x14:account.fee 20 14 108 47 148400:=
 stableAccount.verified (p:=0) (b:=20) (u:=14) (a:=108) (w:=47) (q:=148400) Kq
theorem pays20x15:account.fee 20 15 89 39 159000:=
 stableAccount.verified (p:=0) (b:=20) (u:=15) (a:=89) (w:=39) (q:=159000) Kq
theorem pays20x16:account.fee 20 16 66 29 169600:=
 stableAccount.verified (p:=0) (b:=20) (u:=16) (a:=66) (w:=29) (q:=169600) Kq
theorem nuw8:account.fee 21 6 114 50 75886:=
 stableAccount.verified (p:=0) (b:=21) (u:=6) (a:=114) (w:=50) (q:=75886) Kq
theorem nuw9:account.fee 21 7 176 77 86486:=
 stableAccount.verified (p:=0) (b:=21) (u:=7) (a:=176) (w:=77) (q:=86486) Kq
theorem nux0:account.fee 21 8 222 97 97086:=
 stableAccount.verified (p:=0) (b:=21) (u:=8) (a:=222) (w:=97) (q:=97086) Kq
theorem nux1:account.fee 21 9 218 95 104527:=
 stableAccount.verified (p:=0) (b:=21) (u:=9) (a:=218) (w:=95) (q:=104527) Kq
theorem nuw0:account.fee 21 10 218 95 106000:=
 stableAccount.verified (p:=673492503921074110464) (b:=21) (u:=10) (a:=218) (w:=95) (q:=106000) Kq
theorem nuw1:account.fee 21 11 183 80 116600:=
 stableAccount.verified (p:=0) (b:=21) (u:=11) (a:=183) (w:=80) (q:=116600) Kq
theorem nuw2:account.fee 21 12 176 77 127200:=
 stableAccount.verified (p:=0) (b:=21) (u:=12) (a:=176) (w:=77) (q:=127200) Kq
theorem nuw3:account.fee 21 13 156 68 137800:=
 stableAccount.verified (p:=0) (b:=21) (u:=13) (a:=156) (w:=68) (q:=137800) Kq
theorem nuw4:account.fee 21 14 126 55 148400:=
 stableAccount.verified (p:=0) (b:=21) (u:=14) (a:=126) (w:=55) (q:=148400) Kq
theorem nuw5:account.fee 21 15 89 39 159000:=
 stableAccount.verified (p:=0) (b:=21) (u:=15) (a:=89) (w:=39) (q:=159000) Kq
theorem nuw6:account.fee 21 16 66 29 169600:=
 stableAccount.verified (p:=0) (b:=21) (u:=16) (a:=66) (w:=29) (q:=169600) Kq
theorem nuw7:account.fee 21 17 78 34 60428:=
 stableAccount.verified (p:=0) (b:=21) (u:=17) (a:=78) (w:=34) (q:=60428) Kq
theorem nux9:account.fee 22 6 82 36 75886:=
 stableAccount.verified (p:=0) (b:=22) (u:=6) (a:=82) (w:=36) (q:=75886) Kq
theorem nuy0:account.fee 22 7 158 69 86486:=
 stableAccount.verified (p:=0) (b:=22) (u:=7) (a:=158) (w:=69) (q:=86486) Kq
theorem nuy1:account.fee 22 8 190 83 97086:=
 stableAccount.verified (p:=0) (b:=22) (u:=8) (a:=190) (w:=83) (q:=97086) Kq
theorem nuy2:account.fee 22 9 213 93 107686:=
 stableAccount.verified (p:=0) (b:=22) (u:=9) (a:=213) (w:=93) (q:=107686) Kq
theorem nux2:account.fee 22 10 213 93 106000:=
 stableAccount.verified (p:=0) (b:=22) (u:=10) (a:=213) (w:=93) (q:=106000) Kq
theorem nux3:account.fee 22 11 197 86 116600:=
 stableAccount.verified (p:=0) (b:=22) (u:=11) (a:=197) (w:=86) (q:=116600) Kq
theorem nux4:account.fee 22 12 176 77 127200:=
 stableAccount.verified (p:=0) (b:=22) (u:=12) (a:=176) (w:=77) (q:=127200) Kq
def neq9:List Claim:=[(20,14,108,47,148400),(20,15,89,39,159000),(20,16,66,29,169600),(21,6,114,50,75886),(21,7,176,77,86486),(21,8,222,97,97086),(21,9,218,95,104527),(21,10,218,95,106000),(21,11,183,80,116600),(21,12,176,77,127200),(21,13,156,68,137800),(21,14,126,55,148400),(21,15,89,39,159000),(21,16,66,29,169600),(21,17,78,34,60428),(22,6,82,36,75886),(22,7,158,69,86486),(22,8,190,83,97086),(22,9,213,93,107686),(22,10,213,93,106000),(22,11,197,86,116600),(22,12,176,77,127200)]
theorem nv7w:Redeemed neq9:=
 earned pays20x14 (earned pays20x15 (earned pays20x16 (earned nuw8 (earned nuw9 (earned nux0 (earned nux1 (earned nuw0 (earned nuw1 (earned nuw2 (earned nuw3 (earned nuw4 (earned nuw5 (earned nuw6 (earned nuw7 (earned nux9 (earned nuy0 (earned nuy1 (earned nuy2 (earned nux2 (earned nux3 (earned nux4 (zeroDue))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers Vector18
def claims:List Claim:=neo1++(neo2++(nep3++(neq3++(neq4++(neq5++(neq6++(neq7++(neq8++(neq9++(neo3++(neo4++(neo5++(neo6++(neo7++(neo8++(neo9++(nep0++(nep1++(nep2++(nep4++(nep5++(nep6++(nep7++(nep8++(nep9++(neq0++(neq1++(neq2))))))))))))))))))))))))))))
theorem accounts:Redeemed claims:=together nv64 (together nv65 (together nv7g (together nv7q (together nv7r (together nv7s (together nv7t (together nv7u (together nv7v (together nv7w (together nv66 (together nv67 (together nv68 (together nv69 (together nv7a (together nv7b (together nv7c (together nv7d (together nv7e (together nv7f (together nv7h (together nv7i (together nv7j (together nv7k (together nv7l (together nv7m (together nv7n (together nv7o (nv7p))))))))))))))))))))))))))))
end Aster71.Contact.Window18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Window18
open Tests Layers
theorem ng0O:CorrectRows (multiCheck feeRule claims) na8h:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8h) Kq
theorem ng0P:CorrectRows (multiCheck feeRule claims) na8i:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8i) Kq
theorem ng0Q:CorrectRows (multiCheck feeRule claims) na8j:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8j) Kq
theorem ng0R:CorrectRows (multiCheck feeRule claims) na8k:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8k) Kq
theorem ng0T:CorrectRows (multiCheck feeRule claims) na8m:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8m) Kq
theorem ng0U:CorrectRows (multiCheck feeRule claims) na8n:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8n) Kq
theorem ng0V:CorrectRows (multiCheck feeRule claims) na8o:=
 auditRows (f:=multiCheck feeRule claims) (xs:=na8o) Kq
end Aster71.Contact.Window18
end
end
