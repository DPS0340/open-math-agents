import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2

/-! Exhaustive Graham-leaf branch-and-bound certificate proving H1 in the exponent-11 branch. -/

namespace OMA.Gem11ForceEleven

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

def smallPrimes : List ℕ := [5, 7, 11, 13, 17, 19]

def notPrimeSmall (r : ℕ) : Bool :=
  smallPrimes.any (fun d => d < r && r % d == 0)

def strip2 : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 == 0 then strip2 fuel (n / 2) else n

def strip3 : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % 3 == 0 then
      let res := strip3 fuel (n / 3)
      (res.1 + 1, res.2)
    else (0, n)

def skipOne (r rv3 po : ℕ) : Bool :=
  r % 2 == 0 || r % 3 == 0 || r == 7 || r == 17 ||
  r == 67 || r == 83 || r == 331 || r == 661 || r == 11 ||
  notPrimeSmall r ||
  let s2 := strip2 12 (r + 1)
  let res := strip3 9 s2
  if res.2 % 2 == 0 || res.2 % 3 == 0 then false
  else decide (rv3 < res.1) || (po % res.2 != 0)

def allSkipRange : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, lo, hi, rv3, po =>
    if hi ≤ lo then true else if lo + 1 == hi then skipOne lo rv3 po else false
  | d + 1, lo, hi, rv3, po =>
    if hi ≤ lo then true
    else if lo + 1 == hi then skipOne lo rv3 po
    else
      let mid := (lo + hi) / 2
      allSkipRange d lo mid rv3 po && allSkipRange d mid hi rv3 po

def nextMers (lo : ℕ) : ℕ :=
  if lo ≤ 31 then 31 else if lo ≤ 127 then 127 else 8191

inductive Cert
  | U (hi : ℕ)
  | B (p : ℕ) (yes no : Cert)

def checkCert (lo rv3 num den : ℕ) (openL : List ℕ) : Cert → Bool
  | .U hi =>
    decide (lo ≤ hi) && decide (5 ≤ hi) && decide (hi ≤ 8191) &&
    allSkipRange 10 lo hi rv3 openL.prod &&
    let c := openL.length + rv3
    let mm := nextMers hi
    decide ((2 ^ 30 + 1) * 4096 * num * (hi + 1) ^ c * (mm + 1) <
            2 ^ 30 * 6561 * den * (hi - 1) ^ c * (mm - 3))
  | .B p yes no =>
    decide (lo ≤ p) && allSkipRange 10 lo p rv3 openL.prod &&
    let s2 := strip2 12 (p + 1)
    let res := strip3 9 s2
    decide (res.2 % 3 != 0) && decide (res.1 ≤ rv3) &&
    checkCert (p + 1) (rv3 - res.1) (num * (p + 1)) (den * p)
      (p :: openL.filter (fun q => (p + 1) % q != 0)) yes &&
    checkCert (p + 1) rv3 num den openL no

def theCert : Cert :=
  (.B 19 (.B 23 (.B 31 (.B 37 (.B 47 (.B 53 (.B 61 (.B 71 (.B 73 (.B 127 (.B 211 (.B 283 (.B 367
  (.U 417) (.U 386)) (.U 352)) (.B 283 (.U 341) (.U 314))) (.B 211 (.U 252) (.U 229))) (.B 127
  (.B 211 (.U 262) (.U 241)) (.U 182))) (.B 73 (.B 127 (.B 137 (.B 191 (.B 211 (.U 339) (.U
  304)) (.B 211 (.B 281 (.U 282) (.U 301)) (.U 273))) (.B 191 (.B 211 (.B 281 (.U 311) (.U 329))
  (.B 281 (.U 282) (.U 300))) (.B 211 (.B 281 (.U 282) (.U 298)) (.U 274)))) (.B 137 (.B 191 (.B
  211 (.U 244) (.U 223)) (.U 203)) (.B 191 (.B 211 (.U 248) (.U 229)) (.U 211)))) (.B 127 (.B
  137 (.B 191 (.B 211 (.U 255) (.U 235)) (.B 211 (.U 233) (.U 216))) (.B 191 (.B 211 (.U 258)
  (.U 239)) (.B 211 (.U 238) (.U 222)))) (.B 137 (.U 165) (.U 175))))) (.B 71 (.B 73 (.B 127 (.B
  211 (.U 250) (.U 230)) (.U 175)) (.B 127 (.U 188) (.U 146))) (.B 73 (.B 127 (.B 137 (.B 191
  (.B 211 (.U 243) (.U 225)) (.U 208)) (.B 191 (.B 211 (.U 247) (.U 230)) (.B 211 (.U 229) (.U
  214)))) (.B 137 (.U 160) (.U 170))) (.B 127 (.B 137 (.U 173) (.U 181)) (.B 137 (.U 138) (.U
  146)))))) (.B 61 (.B 71 (.B 73 (.B 107 (.B 127 (.U 260) (.U 195)) (.B 127 (.B 137 (.B 191 (.B
  281 (.B 283 (.U 321) (.U 297)) (.B 283 (.U 339) (.U 315))) (.B 281 (.U 282) (.B 283 (.U 305)
  (.U 286)))) (.B 191 (.B 281 (.B 283 (.U 314) (.U 294)) (.B 283 (.U 330) (.U 310))) (.B 281 (.U
  282) (.B 283 (.U 302) (.U 285))))) (.B 137 (.B 191 (.U 239) (.U 220)) (.B 191 (.U 243) (.U
  225))))) (.B 107 (.B 127 (.U 208) (.U 160)) (.B 127 (.B 137 (.B 191 (.U 249) (.U 230)) (.B 191
  (.U 252) (.U 235))) (.B 137 (.U 181) (.U 189))))) (.B 73 (.B 107 (.B 127 (.B 137 (.B 191 (.U
  253) (.U 231)) (.B 191 (.U 255) (.U 236))) (.B 137 (.U 176) (.U 185))) (.B 127 (.B 137 (.B 191
  (.U 278) (.U 258)) (.B 191 (.U 278) (.U 259))) (.B 137 (.B 191 (.U 221) (.U 206)) (.B 191 (.U
  226) (.U 212))))) (.B 107 (.B 127 (.B 137 (.U 189) (.B 191 (.U 210) (.U 197))) (.B 137 (.U
  147) (.U 157))) (.B 127 (.B 137 (.B 191 (.U 230) (.U 216)) (.B 191 (.U 234) (.U 221))) (.B 137
  (.U 175) (.U 183)))))) (.B 71 (.B 73 (.B 107 (.B 127 (.U 200) (.U 154)) (.B 127 (.B 137 (.B
  191 (.U 239) (.U 222)) (.B 191 (.U 243) (.U 227))) (.B 137 (.U 175) (.U 184)))) (.B 107 (.B
  127 (.U 167) (.U 131)) (.B 127 (.B 137 (.U 187) (.B 191 (.U 205) (.U 194))) (.B 137 (.U 150)
  (.U 159))))) (.B 73 (.B 107 (.B 127 (.B 137 (.U 182) (.U 190)) (.B 137 (.U 142) (.U 153))) (.B
  127 (.B 137 (.B 191 (.U 223) (.U 209)) (.B 191 (.U 227) (.U 214))) (.B 137 (.U 170) (.U
  178)))) (.B 107 (.B 127 (.B 137 (.U 155) (.U 164)) (.U 133)) (.B 127 (.B 137 (.U 181) (.U
  187)) (.B 137 (.U 149) (.U 157)))))))) (.B 53 (.B 61 (.B 71 (.B 73 (.B 127 (.B 137 (.U 206)
  (.B 191 (.B 211 (.U 252) (.U 232)) (.B 211 (.U 230) (.U 214)))) (.B 137 (.U 151) (.U 164)))
  (.B 127 (.B 137 (.U 167) (.U 177)) (.B 137 (.U 138) (.U 138)))) (.B 73 (.B 107 (.B 127 (.U
  171) (.U 128)) (.B 127 (.B 137 (.B 191 (.U 209) (.U 194)) (.B 191 (.B 211 (.U 230) (.U 215))
  (.U 201))) (.B 137 (.U 150) (.U 161)))) (.B 107 (.B 127 (.U 143) (.U 128)) (.B 127 (.B 137 (.U
  163) (.U 172)) (.B 137 (.U 138) (.U 139)))))) (.B 71 (.B 73 (.B 127 (.B 137 (.U 161) (.U 171))
  (.U 134)) (.B 127 (.B 137 (.U 138) (.U 147)) (.U 128))) (.B 73 (.B 107 (.B 127 (.U 139) (.U
  128)) (.B 127 (.B 137 (.U 158) (.U 167)) (.U 135))) (.B 107 (.B 127 (.U 128) (.U 128)) (.B 127
  (.B 137 (.U 138) (.U 147)) (.U 128)))))) (.B 61 (.B 71 (.B 73 (.B 107 (.B 127 (.B 137 (.U 178)
  (.U 187)) (.B 137 (.U 138) (.U 145))) (.B 127 (.B 137 (.B 191 (.U 223) (.U 208)) (.B 191 (.U
  228) (.U 214))) (.B 137 (.U 165) (.U 174)))) (.B 107 (.B 127 (.B 137 (.U 148) (.U 158)) (.U
  128)) (.B 127 (.B 137 (.U 177) (.U 184)) (.B 137 (.U 143) (.U 152))))) (.B 73 (.B 107 (.B 127
  (.B 137 (.U 172) (.U 180)) (.B 137 (.U 138) (.U 145))) (.B 127 (.B 137 (.B 191 (.U 210) (.U
  198)) (.B 191 (.U 215) (.U 204))) (.B 137 (.U 162) (.U 170)))) (.B 107 (.B 127 (.B 137 (.U
  147) (.U 156)) (.U 128)) (.B 127 (.B 137 (.U 172) (.U 179)) (.B 137 (.U 143) (.U 151)))))) (.B
  71 (.B 73 (.B 107 (.B 127 (.B 137 (.U 143) (.U 154)) (.U 128)) (.B 127 (.B 137 (.U 172) (.U
  179)) (.B 137 (.U 139) (.U 148)))) (.B 107 (.B 127 (.U 134) (.U 128)) (.B 127 (.B 137 (.U 150)
  (.U 158)) (.U 132)))) (.B 73 (.B 107 (.B 127 (.B 137 (.U 143) (.U 152)) (.U 128)) (.B 127 (.B
  137 (.U 168) (.U 175)) (.B 137 (.U 139) (.U 148)))) (.B 107 (.B 127 (.U 135) (.U 128)) (.B 127
  (.B 137 (.U 149) (.U 156)) (.U 133)))))))) (.B 47 (.B 53 (.B 61 (.B 71 (.B 127 (.B 151 (.U
  179) (.U 165)) (.U 130)) (.B 113 (.B 127 (.B 137 (.U 145) (.U 156)) (.U 128)) (.B 127 (.B 137
  (.B 151 (.U 165) (.U 153)) (.B 151 (.U 174) (.U 162))) (.U 132)))) (.B 71 (.B 127 (.U 139) (.U
  128)) (.B 113 (.B 127 (.U 132) (.U 128)) (.B 127 (.B 137 (.U 138) (.U 139)) (.U 128))))) (.B
  61 (.B 71 (.B 107 (.B 127 (.U 149) (.U 128)) (.B 113 (.B 127 (.B 137 (.U 161) (.U 169)) (.U
  137)) (.B 127 (.B 137 (.B 151 (.U 179) (.U 167)) (.B 151 (.U 186) (.U 174))) (.B 137 (.U 138)
  (.U 144))))) (.B 107 (.B 113 (.B 127 (.B 137 (.U 138) (.U 141)) (.U 128)) (.B 127 (.B 137 (.U
  139) (.U 148)) (.U 128))) (.B 113 (.B 127 (.B 137 (.U 158) (.U 166)) (.B 137 (.U 138) (.U
  138))) (.B 127 (.B 137 (.B 151 (.U 174) (.U 164)) (.B 151 (.U 181) (.U 171))) (.B 137 (.U 138)
  (.U 144)))))) (.B 71 (.B 107 (.B 127 (.U 128) (.U 128)) (.B 113 (.B 127 (.B 137 (.U 138) (.U
  145)) (.U 128)) (.B 127 (.B 137 (.U 143) (.U 151)) (.U 128)))) (.B 107 (.B 113 (.B 127 (.U
  128) (.U 128)) (.B 127 (.U 129) (.U 128))) (.B 113 (.B 127 (.B 137 (.U 138) (.U 144)) (.U
  128)) (.B 127 (.B 137 (.U 143) (.U 150)) (.U 128))))))) (.B 53 (.B 61 (.B 71 (.B 113 (.B 127
  (.U 128) (.U 128)) (.B 127 (.U 133) (.U 128))) (.B 107 (.U 115) (.B 113 (.B 127 (.U 128) (.U
  128)) (.B 127 (.U 134) (.U 128))))) (.B 71 (.B 113 (.U 114) (.U 122)) (.B 107 (.U 108) (.B 113
  (.U 116) (.U 125))))) (.B 61 (.B 71 (.B 107 (.B 113 (.U 121) (.B 127 (.U 128) (.U 128))) (.B
  113 (.B 127 (.B 137 (.U 138) (.U 139)) (.U 128)) (.B 127 (.B 137 (.U 138) (.U 145)) (.U
  128)))) (.B 107 (.B 113 (.U 124) (.B 127 (.U 128) (.U 128))) (.B 113 (.B 127 (.B 137 (.U 138)
  (.U 139)) (.U 128)) (.B 127 (.B 137 (.U 138) (.U 145)) (.U 128))))) (.B 71 (.B 107 (.U 111)
  (.B 113 (.B 127 (.U 128) (.U 128)) (.B 127 (.U 128) (.U 128)))) (.B 107 (.B 113 (.U 114) (.U
  115)) (.B 113 (.B 127 (.U 128) (.U 128)) (.B 127 (.U 130) (.U 128))))))))) (.B 37 (.B 47 (.B
  53 (.B 71 (.B 73 (.B 127 (.U 130) (.U 128)) (.U 121)) (.B 73 (.B 127 (.U 132) (.U 128)) (.U
  124))) (.B 71 (.B 73 (.B 107 (.B 127 (.U 128) (.U 128)) (.B 127 (.B 137 (.U 138) (.U 144)) (.U
  128))) (.B 107 (.U 109) (.B 127 (.U 129) (.U 128)))) (.B 73 (.B 107 (.B 127 (.U 128) (.U 128))
  (.B 127 (.B 137 (.U 138) (.U 144)) (.U 128))) (.B 107 (.U 114) (.B 127 (.U 130) (.U 128))))))
  (.B 53 (.B 71 (.B 73 (.U 111) (.U 97)) (.B 73 (.B 107 (.U 108) (.U 116)) (.U 102))) (.B 71 (.B
  73 (.B 107 (.U 108) (.B 127 (.U 128) (.U 128))) (.B 107 (.U 108) (.U 115))) (.B 73 (.B 107 (.U
  108) (.B 127 (.U 128) (.U 128))) (.B 107 (.U 108) (.U 118)))))) (.B 47 (.B 53 (.B 71 (.U 92)
  (.U 98)) (.B 71 (.B 107 (.U 108) (.U 110)) (.B 107 (.U 108) (.U 113)))) (.B 53 (.B 71 (.U 77)
  (.U 84)) (.B 71 (.U 94) (.U 99)))))) (.B 31 (.B 37 (.B 47 (.B 53 (.B 61 (.B 71 (.B 73 (.B 127
  (.U 161) (.U 128)) (.B 127 (.U 139) (.U 128))) (.B 73 (.B 107 (.B 127 (.U 131) (.U 128)) (.B
  127 (.U 159) (.U 129))) (.B 107 (.U 122) (.B 127 (.U 140) (.U 128))))) (.B 71 (.B 73 (.B 127
  (.U 136) (.U 128)) (.B 127 (.U 128) (.U 128))) (.B 73 (.B 107 (.U 119) (.B 127 (.U 137) (.U
  128))) (.B 107 (.U 108) (.B 127 (.U 128) (.U 128)))))) (.B 61 (.B 71 (.B 73 (.B 107 (.B 127
  (.U 145) (.U 128)) (.B 127 (.U 171) (.U 141))) (.B 107 (.B 127 (.U 128) (.U 128)) (.B 127 (.U
  151) (.U 128)))) (.B 73 (.B 107 (.B 127 (.U 145) (.U 128)) (.B 127 (.U 167) (.U 141))) (.B 107
  (.B 127 (.U 129) (.U 128)) (.B 127 (.U 150) (.U 128))))) (.B 71 (.B 73 (.B 107 (.B 127 (.U
  128) (.U 128)) (.B 127 (.U 148) (.U 128))) (.B 107 (.U 117) (.B 127 (.U 133) (.U 128)))) (.B
  73 (.B 107 (.B 127 (.U 128) (.U 128)) (.B 127 (.U 147) (.U 128))) (.B 107 (.U 120) (.B 127 (.U
  134) (.U 128))))))) (.B 53 (.B 61 (.B 71 (.B 73 (.B 127 (.U 130) (.U 128)) (.U 122)) (.B 73
  (.B 107 (.U 112) (.B 127 (.U 131) (.U 128))) (.B 107 (.U 108) (.U 125)))) (.B 71 (.B 73 (.U
  119) (.U 105)) (.B 73 (.B 107 (.U 108) (.U 122)) (.B 107 (.U 108) (.U 109))))) (.B 61 (.B 71
  (.B 73 (.B 107 (.B 127 (.U 128) (.U 128)) (.B 127 (.U 142) (.U 128))) (.B 107 (.U 112) (.B 127
  (.U 129) (.U 128)))) (.B 73 (.B 107 (.B 127 (.U 128) (.U 128)) (.B 127 (.U 142) (.U 128))) (.B
  107 (.U 115) (.B 127 (.U 130) (.U 128))))) (.B 71 (.B 73 (.B 107 (.U 109) (.B 127 (.U 128) (.U
  128))) (.B 107 (.U 108) (.U 120))) (.B 73 (.B 107 (.U 113) (.B 127 (.U 128) (.U 128))) (.B 107
  (.U 108) (.U 123))))))) (.B 47 (.B 53 (.B 61 (.B 71 (.B 113 (.U 114) (.U 116)) (.B 107 (.U
  108) (.B 113 (.U 114) (.U 119)))) (.B 71 (.U 100) (.U 105))) (.B 61 (.B 71 (.B 107 (.U 108)
  (.B 113 (.U 123) (.B 127 (.U 128) (.U 128)))) (.B 107 (.U 110) (.B 113 (.U 126) (.B 127 (.U
  128) (.U 128))))) (.B 71 (.B 107 (.U 108) (.B 113 (.U 114) (.U 116))) (.B 107 (.U 108) (.B 113
  (.U 114) (.U 118)))))) (.B 53 (.B 61 (.B 71 (.U 96) (.U 101)) (.B 71 (.U 85) (.U 91))) (.B 61
  (.B 71 (.B 107 (.U 108) (.U 112)) (.B 107 (.U 108) (.B 113 (.U 114) (.U 115)))) (.B 71 (.U
  100) (.U 104)))))) (.B 37 (.B 47 (.B 53 (.B 71 (.B 73 (.U 90) (.U 80)) (.B 73 (.U 96) (.U
  87))) (.B 71 (.B 73 (.B 107 (.U 108) (.U 108)) (.U 98)) (.B 73 (.B 107 (.U 108) (.U 111)) (.U
  102)))) (.B 53 (.B 71 (.U 72) (.B 73 (.U 82) (.U 75))) (.B 71 (.B 73 (.U 93) (.U 85)) (.B 73
  (.U 97) (.U 90))))) (.B 47 (.B 53 (.B 71 (.U 72) (.U 73)) (.B 71 (.U 83) (.U 87))) (.B 53 (.U
  65) (.B 71 (.U 74) (.U 78))))))) (.B 23 (.B 29 (.B 31 (.B 47 (.B 53 (.B 61 (.B 127 (.U 128)
  (.U 128)) (.U 110)) (.B 61 (.B 71 (.B 127 (.U 133) (.U 128)) (.B 107 (.U 118) (.B 127 (.U 134)
  (.U 128)))) (.B 71 (.U 124) (.B 107 (.U 108) (.U 126))))) (.B 53 (.B 61 (.B 71 (.U 101) (.U
  106)) (.B 71 (.U 87) (.U 93))) (.B 61 (.B 71 (.B 107 (.U 108) (.U 119)) (.B 107 (.U 108) (.U
  121))) (.B 71 (.U 104) (.B 107 (.U 108) (.U 108)))))) (.B 47 (.B 53 (.U 71) (.B 71 (.U 83) (.U
  88))) (.B 53 (.U 62) (.B 71 (.U 73) (.U 78))))) (.B 31 (.B 47 (.B 53 (.B 59 (.B 61 (.U 110)
  (.U 96)) (.B 61 (.B 71 (.B 79 (.U 120) (.U 107)) (.B 79 (.U 123) (.B 89 (.U 90) (.U 111))))
  (.B 71 (.B 79 (.U 104) (.U 94)) (.B 79 (.U 108) (.B 89 (.U 90) (.U 98)))))) (.B 59 (.B 61 (.B
  71 (.U 123) (.B 107 (.U 108) (.U 125))) (.B 71 (.U 107) (.B 107 (.U 108) (.U 111)))) (.B 61
  (.B 71 (.B 79 (.B 107 (.U 110) (.B 127 (.U 128) (.U 128))) (.B 89 (.U 100) (.B 107 (.U 108)
  (.U 122)))) (.B 79 (.B 107 (.U 114) (.B 127 (.U 128) (.U 128))) (.B 89 (.U 105) (.B 107 (.U
  108) (.U 124))))) (.B 71 (.B 79 (.B 107 (.U 108) (.U 119)) (.B 89 (.U 90) (.B 107 (.U 108) (.U
  109)))) (.B 79 (.B 107 (.U 108) (.U 121)) (.B 89 (.U 94) (.B 107 (.U 108) (.U 112)))))))) (.B
  53 (.B 59 (.B 61 (.B 71 (.U 86) (.U 92)) (.B 71 (.U 76) (.U 82))) (.B 61 (.B 71 (.B 79 (.U 99)
  (.U 90)) (.B 79 (.U 104) (.B 89 (.U 90) (.U 95)))) (.B 71 (.B 79 (.U 88) (.U 80)) (.B 79 (.U
  93) (.U 86))))) (.B 59 (.B 61 (.B 71 (.U 104) (.U 107)) (.B 71 (.U 93) (.U 97))) (.B 61 (.B 71
  (.B 79 (.B 107 (.U 108) (.U 115)) (.B 89 (.U 90) (.U 105))) (.B 79 (.B 107 (.U 108) (.U 117))
  (.B 89 (.U 91) (.B 107 (.U 108) (.U 109))))) (.B 71 (.B 79 (.U 103) (.B 89 (.U 90) (.U 95)))
  (.B 79 (.U 106) (.B 89 (.U 90) (.U 99)))))))) (.B 47 (.B 53 (.B 59 (.U 64) (.U 69)) (.B 59 (.B
  71 (.U 74) (.U 80)) (.B 71 (.U 79) (.B 79 (.U 89) (.U 83))))) (.B 53 (.B 59 (.U 60) (.U 62))
  (.B 59 (.U 71) (.B 71 (.U 72) (.U 75))))))) (.B 29 (.B 31 (.B 47 (.B 53 (.B 61 (.B 71 (.U 83)
  (.U 89)) (.B 71 (.U 73) (.U 80))) (.B 61 (.B 71 (.U 100) (.U 104)) (.B 71 (.U 90) (.U 94))))
  (.B 53 (.B 61 (.B 71 (.U 72) (.U 77)) (.U 70)) (.B 61 (.B 71 (.U 87) (.U 92)) (.B 71 (.U 79)
  (.U 84))))) (.B 47 (.B 53 (.U 55) (.U 70)) (.B 53 (.U 54) (.U 63)))) (.B 31 (.B 47 (.B 53 (.B
  59 (.B 61 (.B 71 (.U 73) (.U 79)) (.B 71 (.U 72) (.U 72))) (.B 61 (.B 71 (.U 78) (.B 79 (.U
  90) (.U 83))) (.B 71 (.U 72) (.U 76)))) (.B 59 (.B 61 (.B 71 (.U 90) (.U 94)) (.B 71 (.U 81)
  (.U 86))) (.B 61 (.B 71 (.B 79 (.U 100) (.B 89 (.U 90) (.U 92))) (.B 79 (.U 103) (.B 89 (.U
  90) (.U 96)))) (.B 71 (.B 79 (.U 91) (.U 85)) (.B 79 (.U 94) (.U 89)))))) (.B 53 (.B 59 (.B 61
  (.U 70) (.U 64)) (.B 61 (.B 71 (.U 72) (.U 74)) (.U 68))) (.B 59 (.B 61 (.B 71 (.U 79) (.U
  84)) (.B 71 (.U 72) (.U 77))) (.B 61 (.B 71 (.B 79 (.U 88) (.U 83)) (.B 79 (.U 92) (.U 87)))
  (.B 71 (.U 76) (.B 79 (.U 85) (.U 80))))))) (.B 47 (.B 53 (.U 56) (.B 59 (.U 64) (.U 68))) (.B
  53 (.U 54) (.B 59 (.U 60) (.U 63))))))))

set_option maxHeartbeats 4000000 in
private theorem theCert_ok :
    checkCert 13 7 6 5 [5] theCert = true := by
  decide +kernel

private theorem notPrimeSmall_sound {r : ℕ} (h : notPrimeSmall r = true) : ¬ r.Prime := by
  intro hr
  dsimp [notPrimeSmall, smallPrimes] at h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  have hdiv : ∀ d : ℕ, d.Prime → d < r → r % d = 0 → False := fun d hd hlt hmod => by
    have := (Nat.prime_dvd_prime_iff_eq hd hr).mp (Nat.dvd_of_mod_eq_zero hmod)
    omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hdiv 5 (by decide) h1 h2
  · exact hdiv 7 (by decide) h1 h2
  · exact hdiv 11 (by decide) h1 h2
  · exact hdiv 13 (by decide) h1 h2
  · exact hdiv 17 (by decide) h1 h2
  · exact hdiv 19 (by decide) h1 h2

private theorem strip2_spec : ∀ fuel n : ℕ, ∃ a : ℕ, 2 ^ a * strip2 fuel n = n := by
  intro fuel
  induction fuel with
  | zero => intro n; exact ⟨0, by simp [strip2]⟩
  | succ f ih =>
    intro n
    dsimp [strip2]
    split_ifs with h
    · obtain ⟨a, ha⟩ := ih (n / 2)
      refine ⟨a + 1, ?_⟩
      have h2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      calc 2 ^ (a + 1) * strip2 f (n / 2)
          = 2 * (2 ^ a * strip2 f (n / 2)) := by rw [pow_succ']; ring
        _ = 2 * (n / 2) := by rw [ha]
        _ = n := Nat.mul_div_cancel' h2
    · exact ⟨0, by simp⟩

private theorem strip3_spec :
    ∀ fuel n : ℕ, 3 ^ (strip3 fuel n).1 * (strip3 fuel n).2 = n := by
  intro fuel
  induction fuel with
  | zero => intro n; simp [strip3]
  | succ f ih =>
    intro n
    dsimp [strip3]
    split_ifs with h
    · have ha := ih (n / 3)
      have h3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h)
      dsimp only
      calc 3 ^ ((strip3 f (n / 3)).1 + 1) * (strip3 f (n / 3)).2
          = 3 * (3 ^ (strip3 f (n / 3)).1 * (strip3 f (n / 3)).2) := by rw [pow_succ']; ring
        _ = 3 * (n / 3) := by rw [ha]
        _ = n := Nat.mul_div_cancel' h3
    · simp

private theorem fac3_of_strip23 {n : ℕ} (hn : 0 < n)
    (hnd3 : (strip3 9 (strip2 12 n)).2 % 3 ≠ 0) :
    n.factorization 3 = (strip3 9 (strip2 12 n)).1 := by
  obtain ⟨a, ha⟩ := strip2_spec 12 n
  have h3 := strip3_spec 9 (strip2 12 n)
  set v3 := (strip3 9 (strip2 12 n)).1
  set m := (strip3 9 (strip2 12 n)).2
  have heq : 2 ^ a * 3 ^ v3 * m = n := by
    calc 2 ^ a * 3 ^ v3 * m = 2 ^ a * (3 ^ v3 * m) := by ring
      _ = 2 ^ a * strip2 12 n := by rw [h3]
      _ = n := ha
  have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at heq; omega
  have hnd : ¬ 3 ∣ m := fun hd => hnd3 (Nat.mod_eq_zero_of_dvd hd)
  rw [← heq, Nat.factorization_mul (by positivity) hm0,
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd]
  norm_num

private theorem allSkipRange_sound :
    ∀ d lo hi rv3 po : ℕ, allSkipRange d lo hi rv3 po = true →
      ∀ r : ℕ, lo ≤ r → r < hi → skipOne r rv3 po = true := by
  intro d
  induction d with
  | zero =>
    intro lo hi rv3 po h r hlo hhi
    dsimp [allSkipRange] at h
    split_ifs at h with h1 h2
    · omega
    · have : r = lo := by simp only [beq_iff_eq] at h2; omega
      exact this ▸ h
  | succ d ih =>
    intro lo hi rv3 po h r hlo hhi
    dsimp [allSkipRange] at h
    split_ifs at h with h1 h2
    · omega
    · have : r = lo := by simp only [beq_iff_eq] at h2; omega
      exact this ▸ h
    · simp only [Bool.and_eq_true] at h
      have hmid_lo : lo < (lo + hi) / 2 := by simp only [beq_iff_eq] at h2; omega
      have hmid_hi : (lo + hi) / 2 < hi := by omega
      by_cases hrm : r < (lo + hi) / 2
      · exact ih lo ((lo + hi) / 2) rv3 po h.1 r hlo hrm
      · exact ih ((lo + hi) / 2) hi rv3 po h.2 r (by omega) hhi

private theorem tail_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1), ((p : ℚ) + 1) / (p - 1) := by
  classical
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
  let U := T \ L
  let C (p : ℕ) := ((p : ℚ) + 1) / (p - 1)
  let A (p : ℕ) := (p : ℚ) / (p - 1)
  have hLT : L ⊆ T := filter_subset _ _
  have hUT : U ⊆ T := sdiff_subset
  have choice (p : ℕ) : ∃ r, p ∈ U → r ∈ T ∧ r ∣ p + 1 := by
    by_cases h : p ∈ U
    · obtain ⟨ht, hl⟩ := mem_sdiff.mp h
      have hn : ¬ ∀ r ∈ T, ¬ r ∣ p + 1 := fun H => hl (mem_filter.mpr ⟨ht, H⟩)
      push Not at hn
      obtain ⟨r, hr, hd⟩ := hn
      exact ⟨r, fun _ => ⟨hr, hd⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using choice
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro p hpu q hqu he
    exact uniq (f p) (hf p hpu).1 p (hUT hpu) q (hUT hqu) (hf p hpu).2 (he ▸ (hf q hqu).2)
  have himg : U.image f ⊆ T := by
    intro r hr; obtain ⟨p, hp, rfl⟩ := mem_image.mp hr; exact (hf p hp).1
  have hpos (p) (ht : p ∈ T) : (3 : ℚ) < p := by exact_mod_cast (hp p ht).2
  have apos (p) (ht : p ∈ T) : 0 < A p := div_pos (by linarith [hpos p ht]) (by linarith [hpos p ht])
  have cpos (p) (ht : p ∈ T) : 0 < C p := div_pos (by linarith [hpos p ht]) (by linarith [hpos p ht])
  have edge (p) (hu : p ∈ U) : C p ≤ A (f p) := by
    obtain ⟨hr, hd⟩ := hf p hu
    obtain ⟨hprime, _⟩ := hp p (hUT hu)
    obtain ⟨rprime, _⟩ := hp _ hr
    have op := hprime.odd_of_ne_two (by have := (hp p (hUT hu)).2; omega)
    have or' := rprime.odd_of_ne_two (by have := (hp _ hr).2; omega)
    have evenp : 2 ∣ p + 1 := by obtain ⟨k, hk⟩ := op; omega
    have div := Nat.Coprime.mul_dvd_of_dvd_of_dvd or'.coprime_two_left evenp hd
    have hs : (2 : ℚ) * (f p) ≤ p + 1 := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < p + 1) div
    apply (div_le_div_iff₀ (by linarith [hpos p (hUT hu)]) (by linarith [hpos _ hr])).mpr
    nlinarith
  have hcharge : (∏ p ∈ U, C p) ≤ ∏ p ∈ T, A p := calc
    _ ≤ ∏ p ∈ U, A (f p) := prod_le_prod (fun p hu => (cpos p (hUT hu)).le) edge
    _ = ∏ r ∈ U.image f, A r := (prod_image inj).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le himg (fun r hr => (apos r (himg hr)).le)
      (fun r hr _ => (le_div_iff₀ (by linarith [hpos r hr])).mpr (by linarith))
  have hmass : (∏ p ∈ T, ((p : ℚ) + 1) / p) * (∏ p ∈ T, A p) = ∏ p ∈ T, C p := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p ht; dsimp [A, C]
    field_simp [show (p : ℚ) ≠ 0 by linarith [hpos p ht], show (p : ℚ) - 1 ≠ 0 by linarith [hpos p ht]]
  apply (le_of_mul_le_mul_right _ (prod_pos apos))
  change _ ≤ (∏ p ∈ L, C p) * ∏ p ∈ T, A p
  rw [hmass, ← prod_sdiff (f := C) hLT, mul_comm (∏ _ ∈ T \ L, _)]
  exact mul_le_mul_of_nonneg_left hcharge (prod_nonneg fun p hl => (cpos p (hLT hl)).le)

private theorem mersenne_tail (M : Finset ℕ) (m : ℕ) (hm : 5 ≤ m)
    (hlo : ∀ p ∈ M, m ≤ p) (hpow : ∀ p ∈ M, ∃ i : ℕ, p + 1 = 2 ^ i) :
    (∏ p ∈ M, ((p : ℚ) + 1) / (p - 1)) ≤ ((m : ℚ) + 1) / (m - 3) := by
  induction M using Finset.induction_on_min generalizing m with
  | empty =>
    simp only [prod_empty]
    have h : (5 : ℚ) ≤ m := by exact_mod_cast hm
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  | insert p M hmin ih =>
    have hp : p ∉ M := fun h => (lt_irrefl p) (hmin p h)
    have hmp := hlo p (mem_insert_self ..)
    obtain ⟨i, hi⟩ := hpow p (mem_insert_self ..)
    have gap (q : ℕ) (hq : q ∈ M) : 2 * p + 1 ≤ q := by
      obtain ⟨j, hj⟩ := hpow q (mem_insert_of_mem hq)
      have hlt := hmin q hq
      have exp : i < j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 ≤ j by omega)
      rw [pow_succ] at hle; omega
    have htail := ih (2 * p + 1) (by omega) gap (fun q hq => hpow q (mem_insert_of_mem hq))
    rw [prod_insert hp]
    have m5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
    have p5 : (m : ℚ) ≤ p := by exact_mod_cast hmp
    have hfrac : 0 ≤ ((p : ℚ) + 1) / (p - 1) := div_nonneg (by linarith) (by linarith)
    apply (mul_le_mul_of_nonneg_left htail hfrac).trans
    push_cast
    calc
      _ ≤ ((p : ℚ) + 1) / (p - 3) := by
        rw [div_mul_div_comm]
        apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr; nlinarith
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith

private theorem nextMers_ge {p hi : ℕ} (hp : p.Prime) (h3 : 3 < p) (h7 : p ≠ 7)
    (hlo : hi ≤ p) (hhi : hi ≤ 8191) (hpow : ∃ i : ℕ, p + 1 = 2 ^ i) :
    nextMers hi ≤ p := by
  obtain ⟨i, hi_eq⟩ := hpow
  have hnotp : ∀ n a b : ℕ, a * b = n → 1 < a → 1 < b → ¬ n.Prime :=
    fun n a b h ha hb => h ▸ Nat.not_prime_mul (by omega) (by omega)
  have hi_ne : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; omega
    · rintro rfl; omega
    · rintro rfl; omega
    · rintro rfl; exact h7 (by omega)
    · rintro rfl; exact hnotp 15 3 5 (by decide) (by decide) (by decide) (by rw [show 15 = p by omega]; exact hp)
    · rintro rfl; exact hnotp 63 3 21 (by decide) (by decide) (by decide) (by rw [show 63 = p by omega]; exact hp)
    · rintro rfl; exact hnotp 255 3 85 (by decide) (by decide) (by decide) (by rw [show 255 = p by omega]; exact hp)
    · rintro rfl; exact hnotp 511 7 73 (by decide) (by decide) (by decide) (by rw [show 511 = p by omega]; exact hp)
    · rintro rfl; exact hnotp 1023 3 341 (by decide) (by decide) (by decide) (by rw [show 1023 = p by omega]; exact hp)
    · rintro rfl; exact hnotp 2047 23 89 (by decide) (by decide) (by decide) (by rw [show 2047 = p by omega]; exact hp)
    · rintro rfl; exact hnotp 4095 3 1365 (by decide) (by decide) (by decide) (by rw [show 4095 = p by omega]; exact hp)
  dsimp [nextMers]
  split_ifs with h1 h2
  · have : 5 ≤ i := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this; omega
  · have : 7 ≤ i := by
      by_contra hlt; have : i = 5 := by omega
      subst this; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this; omega
  · have : 13 ≤ i := by
      by_contra hlt; have : i = 5 ∨ i = 7 := by omega
      rcases this with rfl | rfl <;> omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this; omega

private structure Inv (R chosen : Finset ℕ) (lo rv3 num den : ℕ) (openL : List ℕ) : Prop where
  sub : chosen ⊆ R
  v3_eq : (∑ p ∈ chosen, (p + 1).factorization 3) + rv3 = 8
  num_eq : num = ∏ p ∈ chosen, (p + 1)
  den_eq : den = ∏ p ∈ chosen, p
  chosen_lt : ∀ p ∈ chosen, p < lo
  rem_ge : ∀ r ∈ R \ chosen, lo ≤ r
  open_sub : ∀ q ∈ openL, q ∈ chosen
  open_nodup : openL.Nodup
  open_free : ∀ q ∈ chosen, (∀ p ∈ chosen, ¬ q ∣ p + 1) → q ∈ openL
  open_cov : ∀ r ∈ R \ chosen, ∀ q, q.Prime → 3 < q → q ∣ r + 1 → q < lo → q ∈ openL

private theorem checkCert_sound {a : ℕ} {R : Finset ℕ}
    (ha : 64 ≤ a)
    (hR : ∀ p ∈ R, p.Prime ∧ p ∉ ({2,3,7,17,67,83,331,661} : Finset ℕ))
    (h11 : 11 ∉ R)
    (E : (2 ^ a + 1) * 2 ^ 13 * (∏ p ∈ R, (p + 1)) = 2 ^ (a + 1) * 3 ^ 8 * (∏ p ∈ R, p)) :
    ∀ c chosen lo rv3 num den openL,
      Inv R chosen lo rv3 num den openL →
      checkCert lo rv3 num den openL c = true → False := by
  have hR2 : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hR p hp).1, fun h => (hR p hp).2 (by simp [h])⟩
  have hR3 : ∀ p ∈ R, p.Prime ∧ 3 < p := fun p hp => by
    have hp' := (hR p hp).1
    have h2 : p ≠ 2 := fun h => (hR p hp).2 (by simp [h])
    have h3 : p ≠ 3 := fun h => (hR p hp).2 (by simp [h])
    have := hp'.two_le; exact ⟨hp', by omega⟩
  have h3R : 3 ∉ R := fun h => (hR 3 h).2 (by decide)
  have h7R : 7 ∉ R := fun h => (hR 7 h).2 (by decide)
  obtain ⟨S1, _, S3, _, _, S6, _, _⟩ := facts hR2 (prime_dvd_prime_pow (e := 8) Nat.prime_three) E
  have hsum3 : ∑ p ∈ R, (p + 1).factorization 3 ≤ 8 := by
    have hcon := congrArg (fun t : ℕ => t.factorization 3) E
    have hne1 : (∏ p ∈ R, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
    have hne2 : (∏ p ∈ R, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hR p hp).1.ne_zero
    rw [Nat.factorization_mul (by positivity) hne1, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hne2, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_prod (fun p _ => by omega), Nat.factorization_prod (fun p hp => (hR p hp).1.ne_zero)] at hcon
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
      Finsupp.single_apply] at hcon
    have hz : ∑ p ∈ R, p.factorization 3 = 0 := Finset.sum_eq_zero fun p hp =>
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        h3R (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR p hp).1).mp hd) ▸ hp)
    rw [hz] at hcon; norm_num at hcon; omega
  have hge_lower : 2 ^ 30 * 6561 * (∏ p ∈ R, p) ≤ (2 ^ 30 + 1) * 4096 * (∏ p ∈ R, (p + 1)) := by
    have hpow : 2 ^ 30 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hE' : (2 ^ a + 1) * 4096 * (∏ p ∈ R, (p + 1)) = 2 ^ a * 6561 * (∏ p ∈ R, p) := by
      have h1 : 2 ^ (a + 1) * 3 ^ 8 = 2 * (2 ^ a * 6561) := by rw [pow_succ]; ring
      have h2 : 2 ^ 13 = 2 * 4096 := by decide
      rw [h1, h2] at E; linarith
    have hmul : (2 ^ a + 1) * 2 ^ 30 ≤ (2 ^ 30 + 1) * 2 ^ a := by nlinarith
    have h1 := Nat.mul_le_mul_right (4096 * ∏ p ∈ R, (p + 1)) hmul
    have h2 : 2 ^ 30 * ((2 ^ a + 1) * 4096 * ∏ p ∈ R, (p + 1)) ≤
        2 ^ a * ((2 ^ 30 + 1) * 4096 * ∏ p ∈ R, (p + 1)) := by linarith
    rw [hE'] at h2
    have h3 : 2 ^ a * (2 ^ 30 * 6561 * ∏ p ∈ R, p) ≤
        2 ^ a * ((2 ^ 30 + 1) * 4096 * ∏ p ∈ R, (p + 1)) := by linarith
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  have hskip_not_mem : ∀ (chosen : Finset ℕ) (lo rv3 num den : ℕ) (openL : List ℕ),
      Inv R chosen lo rv3 num den openL →
      ∀ r : ℕ, lo ≤ r → (∀ r' ∈ R \ chosen, r' < r → False) →
        skipOne r rv3 openL.prod = true → r ∉ R := by
    intro chosen lo rv3 num den openL hinv r _hlo hmin hskip hrR
    have hr_not_ch : r ∉ chosen := fun hc => by have := hinv.chosen_lt r hc; omega
    have hr_diff : r ∈ R \ chosen := Finset.mem_sdiff.mpr ⟨hrR, hr_not_ch⟩
    have hrp := (hR r hrR).1
    have hr3 := (hR3 r hrR).2
    have hrodd : r % 2 ≠ 0 := by
      intro h0; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hrp).mp (Nat.dvd_of_mod_eq_zero h0); omega
    have hrn3 : r % 3 ≠ 0 := by
      intro h0; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp (Nat.dvd_of_mod_eq_zero h0); omega
    have hr7 : r ≠ 7 := fun h => (hR r hrR).2 (by simp [h])
    have hr17 : r ≠ 17 := fun h => (hR r hrR).2 (by simp [h])
    have hr67 : r ≠ 67 := fun h => (hR r hrR).2 (by simp [h])
    have hr83 : r ≠ 83 := fun h => (hR r hrR).2 (by simp [h])
    have hr331 : r ≠ 331 := fun h => (hR r hrR).2 (by simp [h])
    have hr661 : r ≠ 661 := fun h => (hR r hrR).2 (by simp [h])
    have hr11 : r ≠ 11 := fun h => h11 (h ▸ hrR)
    have hr_nps : notPrimeSmall r = false := by
      cases h : notPrimeSmall r with
      | false => rfl
      | true => exact absurd hrp (notPrimeSmall_sound h)
    have hpre : (r % 2 == 0 || r % 3 == 0 || r == 7 || r == 17 ||
        r == 67 || r == 83 || r == 331 || r == 661 || r == 11 || notPrimeSmall r) = false := by
      simp [hrodd, hrn3, hr7, hr17, hr67, hr83, hr331, hr661, hr11, hr_nps]
    dsimp [skipOne] at hskip
    rw [hpre, Bool.false_or] at hskip
    set s2 := strip2 12 (r + 1)
    set res := strip3 9 s2
    by_cases hm23 : (res.2 % 2 == 0 || res.2 % 3 == 0) = true
    · simp [hm23] at hskip
    · simp [hm23] at hskip
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hm23
      obtain ⟨hm2, hm3⟩ := hm23
      obtain ⟨a2, ha2⟩ := strip2_spec 12 (r + 1)
      have h3spec := strip3_spec 9 s2
      have hmul : 2 ^ a2 * 3 ^ res.1 * res.2 = r + 1 := by
        calc 2 ^ a2 * 3 ^ res.1 * res.2 = 2 ^ a2 * (3 ^ res.1 * res.2) := by ring
          _ = 2 ^ a2 * s2 := by rw [h3spec]
          _ = r + 1 := ha2
      rcases hskip with hv3_gt | hmod_ne
      · have h3dvd : 3 ^ res.1 ∣ r + 1 := ⟨2 ^ a2 * res.2, by rw [← hmul]; ring⟩
        have hv3_le : res.1 ≤ (r + 1).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h3dvd
        have hsub_ins : insert r chosen ⊆ R := Finset.insert_subset hrR hinv.sub
        have hsum_ins : (∑ p ∈ insert r chosen, (p + 1).factorization 3) ≤ 8 :=
          (Finset.sum_le_sum_of_subset hsub_ins).trans hsum3
        rw [Finset.sum_insert hr_not_ch] at hsum_ins
        have := hinv.v3_eq; omega
      · have hm_dvd_r1 : res.2 ∣ r + 1 := ⟨2 ^ a2 * 3 ^ res.1, by rw [← hmul]; ring⟩
        have hsf : Squarefree res.2 := Nat.squarefree_iff_prime_squarefree.mpr (fun q hq hqq => by
          have hq2 : q ≠ 2 := fun h => hm2 (Nat.mod_eq_zero_of_dvd ((dvd_mul_right q q).trans hqq |> fun d => h ▸ d))
          have hq3 : q ≠ 3 := fun h => hm3 (Nat.mod_eq_zero_of_dvd ((dvd_mul_right q q).trans hqq |> fun d => h ▸ d))
          exact S6 q hq hq2 (by simpa using hq3) r hrR (hqq.trans hm_dvd_r1))
        have hpf_sub : res.2.primeFactors ⊆ openL.toFinset := by
          intro q hq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hqm := Nat.dvd_of_mem_primeFactors hq
          have hq2 : q ≠ 2 := fun h => hm2 (Nat.mod_eq_zero_of_dvd (h ▸ hqm))
          have hq3 : q ≠ 3 := fun h => hm3 (Nat.mod_eq_zero_of_dvd (h ▸ hqm))
          have hqgt3 : 3 < q := by have := hqp.two_le; omega
          have hqr1 : q ∣ r + 1 := hqm.trans hm_dvd_r1
          have hq_lt_r : q < r := by
            have h2dvd : 2 ∣ r + 1 := by omega
            have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqp).mp hd; omega)
            have h2q : 2 * q ≤ r + 1 := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2dvd hqr1)
            omega
          have hqR : q ∈ R := S1 q hqp hq2 (by simpa using hq3) r hrR hqr1
          have hq_lt_lo : q < lo := by
            by_contra hge
            have hq_not_ch : q ∉ chosen := fun hc => by have := hinv.chosen_lt q hc; omega
            exact hmin q (Finset.mem_sdiff.mpr ⟨hqR, hq_not_ch⟩) hq_lt_r
          exact List.mem_toFinset.mpr (hinv.open_cov r hr_diff q hqp hqgt3 hqr1 hq_lt_lo)
        have hm_dvd_prod : res.2 ∣ openL.prod := by
          rw [← Nat.prod_primeFactors_of_squarefree hsf]
          have h1 : (∏ q ∈ res.2.primeFactors, q) ∣ ∏ q ∈ openL.toFinset, q :=
            Finset.prod_dvd_prod_of_subset _ _ (fun q => q) hpf_sub
          rw [List.prod_toFinset _ hinv.open_nodup] at h1
          simpa using h1
        exact hmod_ne (Nat.mod_eq_zero_of_dvd hm_dvd_prod)
  have hadvance : ∀ (chosen : Finset ℕ) (lo hi rv3 num den : ℕ) (openL : List ℕ),
      Inv R chosen lo rv3 num den openL →
      lo ≤ hi → allSkipRange 10 lo hi rv3 openL.prod = true →
      Inv R chosen hi rv3 num den openL := by
    intro chosen lo hi rv3 num den openL hinv hlohi hall
    have hall' := allSkipRange_sound 10 lo hi rv3 openL.prod hall
    have hnone : ∀ r ∈ R \ chosen, hi ≤ r := by
      intro r hr
      by_contra hlt
      have hne : (R \ chosen).Nonempty := ⟨r, hr⟩
      let r0 := (R \ chosen).min' hne
      have hr0_mem : r0 ∈ R \ chosen := Finset.min'_mem _ hne
      have hr0_le : r0 ≤ r := Finset.min'_le _ r hr
      have hr0_lo : lo ≤ r0 := hinv.rem_ge r0 hr0_mem
      have hr0_hi : r0 < hi := by omega
      have hr0_min : ∀ r' ∈ R \ chosen, r' < r0 → False := fun r' hr' hlt' =>
        Nat.not_lt_of_ge (Finset.min'_le _ r' hr') hlt'
      exact hskip_not_mem chosen lo rv3 num den openL hinv r0 hr0_lo hr0_min
        (hall' r0 hr0_lo hr0_hi) (Finset.mem_sdiff.mp hr0_mem).1
    exact
      { sub := hinv.sub
        v3_eq := hinv.v3_eq
        num_eq := hinv.num_eq
        den_eq := hinv.den_eq
        chosen_lt := fun p hp => lt_of_lt_of_le (hinv.chosen_lt p hp) hlohi
        rem_ge := hnone
        open_sub := hinv.open_sub
        open_nodup := hinv.open_nodup
        open_free := hinv.open_free
        open_cov := fun r hr q hqp hq3 hqr1 _hqhi => by
          have hqR : q ∈ R := S1 q hqp (by omega) (by simpa using (by omega : q ≠ 3)) r
            (Finset.mem_sdiff.mp hr).1 hqr1
          have hq_in_ch : q ∈ chosen := by
            by_contra hnc
            have := hnone q (Finset.mem_sdiff.mpr ⟨hqR, hnc⟩)
            omega
          exact hinv.open_cov r hr q hqp hq3 hqr1 (hinv.chosen_lt q hq_in_ch) }
  intro c
  induction c with
  | U hi =>
    intro chosen lo rv3 num den openL hinv hchk
    dsimp [checkCert] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨⟨⟨hlohi, hhi5⟩, hhi8191⟩, hall⟩, hunder⟩ := hchk
    have hinv' := hadvance chosen lo hi rv3 num den openL hinv hlohi hall
    let T := R \ chosen
    let L := T.filter fun p => ∀ r ∈ T, ¬ r ∣ p + 1
    let pure (p : ℕ) : Prop := ∃ i : ℕ, p + 1 = 2 ^ i
    let M := L.filter pure
    let D := L.filter fun p => ¬ pure p
    let C := fun p : ℕ => ((p : ℚ) + 1) / (p - 1)
    have hLT : L ⊆ T := filter_subset _ _
    have hTL : T ⊆ R := sdiff_subset
    have hpath : (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤ ∏ p ∈ L, C p :=
      tail_bound T (fun p hp => hR3 p (hTL hp)) (fun r hr p hp q hq hd1 hd2 =>
        S3 r (hR3 r (hTL hr)).1 (by have := (hR3 r (hTL hr)).2; omega)
          (by have := (hR3 r (hTL hr)).2; simpa using (by omega : r ≠ 3))
          p (hTL hp) q (hTL hq) hd1 hd2)
    have hmm5 : 5 ≤ nextMers hi := by dsimp [nextMers]; split_ifs <;> omega
    have hMlo : ∀ p ∈ M, nextMers hi ≤ p := fun p hp => by
      have hL := (mem_filter.mp hp).1
      have hT := hLT hL
      have hpR := hTL hT
      exact nextMers_ge (hR3 p hpR).1 (hR3 p hpR).2 (fun h => h7R (h ▸ hpR))
        (hinv'.rem_ge p hT) hhi8191 (mem_filter.mp hp).2
    have hM := mersenne_tail M (nextMers hi) hmm5 hMlo (fun _ hp => (mem_filter.mp hp).2)
    let freeX := chosen.filter fun r => ∀ p ∈ chosen, ¬ r ∣ p + 1
    have hfree_sub : freeX ⊆ openL.toFinset := fun q hq =>
      List.mem_toFinset.mpr (hinv'.open_free q (mem_filter.mp hq).1 (mem_filter.mp hq).2)
    have hfree_card : freeX.card ≤ openL.length :=
      (card_le_card hfree_sub).trans (List.toFinset_card_le openL)
    have hD_card : D.card ≤ openL.length + rv3 := by
      let D3 := D.filter fun p => 3 ∣ p + 1
      let O := D.filter fun p => ¬ 3 ∣ p + 1
      have hDL {p : ℕ} (hp : p ∈ D) : p ∈ T := hLT (mem_filter.mp hp).1
      have hOR {p : ℕ} (hp : p ∈ O) : p ∈ R := (mem_sdiff.mp (hDL (mem_filter.mp hp).1)).1
      have unused (p : ℕ) (hp : p ∈ O) : ∃ r ∈ freeX, r.Prime ∧ 3 < r ∧ r ∣ p + 1 := by
        obtain ⟨hD, h3⟩ := mem_filter.mp hp
        obtain ⟨hleaf, hn⟩ := mem_filter.mp hD
        obtain ⟨hT, nt⟩ := mem_filter.mp hleaf
        rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with yes | ⟨r, rp, rd, ro⟩
        · exact (hn yes).elim
        have r2 : r ≠ 2 := by rintro rfl; exact absurd ro (by decide)
        have r3 : r ≠ 3 := by rintro rfl; exact h3 rd
        have large : 3 < r := by have := rp.two_le; omega
        have rR : r ∈ R := S1 r rp r2 (by simpa using r3) p (hOR hp) rd
        have rX : r ∈ chosen := by
          by_contra hnc; exact nt r (mem_sdiff.mpr ⟨rR, hnc⟩) rd
        refine ⟨r, mem_filter.mpr ⟨rX, ?_⟩, rp, large, rd⟩
        intro q hq qd
        exact (mem_sdiff.mp hT).2 (S3 r rp r2 (by simpa using r3) q (hinv'.sub hq) p (hOR hp) qd rd ▸ hq)
      let f (p : ℕ) := if hp : p ∈ O then (unused p hp).choose else 0
      have spec (p : ℕ) (hp : p ∈ O) : f p ∈ freeX ∧ (f p).Prime ∧ 3 < f p ∧ f p ∣ p + 1 := by
        simpa only [f, dif_pos hp] using (unused p hp).choose_spec
      have hO : O.card ≤ freeX.card := by
        apply card_le_card_of_injOn f (fun p hp => (spec p hp).1)
        intro p hp q hq eq
        obtain ⟨_, pr, gt, dv⟩ := spec p hp
        exact S3 (f p) pr (by omega) (by simpa using (by omega : f p ≠ 3)) p (hOR hp) q (hOR hq) dv
          (eq ▸ (spec q hq).2.2.2)
      have hD3 : D3.card ≤ ∑ p ∈ D3, (p + 1).factorization 3 := calc
        D3.card = ∑ _p ∈ D3, 1 := by simp
        _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
      have dis : Disjoint D3 chosen := disjoint_left.mpr fun p hp => (mem_sdiff.mp (hDL (mem_filter.mp hp).1)).2
      have sub : D3 ∪ chosen ⊆ R := union_subset (fun _ hp => (mem_sdiff.mp (hDL (mem_filter.mp hp).1)).1) hinv'.sub
      have hs := (sum_le_sum_of_subset_of_nonneg (f := fun p => (p + 1).factorization 3) sub
        (fun _ _ _ => Nat.zero_le _)).trans hsum3
      rw [sum_union dis] at hs
      have hc : D3.card + O.card = D.card := card_filter_add_card_filter_not ..
      have := hinv'.v3_eq; omega
    have hhi_q : (5 : ℚ) ≤ hi := by exact_mod_cast hhi5
    have hmm_q : (5 : ℚ) ≤ nextMers hi := by exact_mod_cast hmm5
    have hle {p : ℕ} (hp : p ∈ L) : C p ≤ C hi := by
      have hmp : (hi : ℚ) ≤ p := by exact_mod_cast hinv'.rem_ge p (hLT hp)
      dsimp [C]; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith
    have cp {p : ℕ} (hp : p ∈ L) : 0 ≤ C p := by
      have hmp : (hi : ℚ) ≤ p := by exact_mod_cast hinv'.rem_ge p (hLT hp)
      exact div_nonneg (by linarith) (by linarith)
    have one : 1 ≤ C hi := by dsimp [C]; apply (le_div_iff₀ (by linarith)).mpr; linarith
    have hD : (∏ p ∈ D, C p) ≤ (C hi) ^ (openL.length + rv3) := calc
      _ ≤ ∏ _p ∈ D, C hi := prod_le_prod (fun p hp => cp (mem_filter.mp hp).1) (fun p hp => hle (mem_filter.mp hp).1)
      _ = (C hi) ^ D.card := by simp
      _ ≤ _ := pow_le_pow_right₀ one hD_card
    have hsplit_L : (∏ p ∈ M, C p) * (∏ p ∈ D, C p) = ∏ p ∈ L, C p := prod_filter_mul_prod_filter_not _ _ _
    have htail2 : (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤
        (((hi : ℚ) + 1) / (hi - 1)) ^ (openL.length + rv3) * (((nextMers hi : ℚ) + 1) / (nextMers hi - 3)) := calc
      _ ≤ ∏ p ∈ L, C p := hpath
      _ = (∏ p ∈ D, C p) * (∏ p ∈ M, C p) := by rw [← hsplit_L, mul_comm]
      _ ≤ _ := mul_le_mul hD hM (prod_nonneg fun p hp => cp (mem_filter.mp hp).1)
        (pow_nonneg (by linarith : 0 ≤ C hi) _)
    have hden_pos : (0 : ℚ) < den := by
      rw [hinv'.den_eq]; push_cast
      exact prod_pos fun p hp => by exact_mod_cast (hR p (hinv'.sub hp)).1.pos
    have hch_prod : (∏ p ∈ chosen, ((p : ℚ) + 1) / p) = (num : ℚ) / (den : ℚ) := by
      rw [prod_div_distrib, hinv'.num_eq, hinv'.den_eq]; push_cast; rfl
    have hR_split : (∏ p ∈ R, ((p : ℚ) + 1) / p) =
        ((num : ℚ) / den) * (∏ p ∈ T, ((p : ℚ) + 1) / p) := by
      rw [← hch_prod, mul_comm, prod_sdiff hinv'.sub]
    have hR_ub : (∏ p ∈ R, ((p : ℚ) + 1) / p) ≤
        ((num : ℚ) / den) * ((((hi : ℚ) + 1) / (hi - 1)) ^ (openL.length + rv3) *
          (((nextMers hi : ℚ) + 1) / (nextMers hi - 3))) := by
      rw [hR_split]
      exact mul_le_mul_of_nonneg_left htail2 (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
    have hR_lb : (2 ^ 30 : ℚ) * 6561 ≤ (2 ^ 30 + 1 : ℚ) * 4096 * (∏ p ∈ R, ((p : ℚ) + 1) / p) := by
      have hprod_pos : (0 : ℚ) < ∏ p ∈ R, (p : ℚ) := prod_pos fun p hp => by exact_mod_cast (hR p hp).1.pos
      have hcast : ((2 ^ 30 * 6561 * ∏ p ∈ R, p : ℕ) : ℚ) ≤
          (((2 ^ 30 + 1) * 4096 * ∏ p ∈ R, (p + 1) : ℕ) : ℚ) := by exact_mod_cast hge_lower
      push_cast at hcast
      rw [prod_div_distrib]
      have hmul := (le_div_iff₀ hprod_pos).mpr (by linarith : (2 ^ 30 : ℚ) * 6561 * (∏ p ∈ R, (p : ℚ)) ≤
        (2 ^ 30 + 1 : ℚ) * 4096 * (∏ p ∈ R, ((p : ℚ) + 1)))
      have hring : (2 ^ 30 + 1 : ℚ) * 4096 * ((∏ p ∈ R, ((p : ℚ) + 1)) / (∏ p ∈ R, (p : ℚ))) =
          ((2 ^ 30 + 1 : ℚ) * 4096 * (∏ p ∈ R, ((p : ℚ) + 1))) / (∏ p ∈ R, (p : ℚ)) := by ring
      linarith
    have hunder_q : (2 ^ 30 + 1 : ℚ) * 4096 * num * ((hi : ℚ) + 1) ^ (openL.length + rv3) * ((nextMers hi : ℚ) + 1) <
        2 ^ 30 * 6561 * den * ((hi : ℚ) - 1) ^ (openL.length + rv3) * ((nextMers hi : ℚ) - 3) := by
      have hhi1 : ((hi - 1 : ℕ) : ℚ) = (hi : ℚ) - 1 := Nat.cast_sub (by omega)
      have hmm3 : ((nextMers hi - 3 : ℕ) : ℚ) = (nextMers hi : ℚ) - 3 := Nat.cast_sub (by omega)
      have hcast : (((2 ^ 30 + 1) * 4096 * num * (hi + 1) ^ (openL.length + rv3) * (nextMers hi + 1) : ℕ) : ℚ) <
          ((2 ^ 30 * 6561 * den * (hi - 1) ^ (openL.length + rv3) * (nextMers hi - 3) : ℕ) : ℚ) := by
        exact_mod_cast hunder
      push_cast at hcast
      rw [hhi1, hmm3] at hcast
      linarith
    have hden_all_pos : (0 : ℚ) < den * ((hi : ℚ) - 1) ^ (openL.length + rv3) * ((nextMers hi : ℚ) - 3) :=
      mul_pos (mul_pos hden_pos (pow_pos (by linarith) _)) (by linarith)
    have hstrict : (2 ^ 30 + 1 : ℚ) * 4096 *
        (((num : ℚ) / den) * ((((hi : ℚ) + 1) / (hi - 1)) ^ (openL.length + rv3) *
          (((nextMers hi : ℚ) + 1) / (nextMers hi - 3)))) <
        2 ^ 30 * 6561 := by
      rw [div_pow]
      have h1 : (2 ^ 30 + 1 : ℚ) * 4096 *
          (((num : ℚ) / den) * ((((hi : ℚ) + 1) ^ (openL.length + rv3) / ((hi : ℚ) - 1) ^ (openL.length + rv3)) *
            (((nextMers hi : ℚ) + 1) / ((nextMers hi : ℚ) - 3)))) =
          ((2 ^ 30 + 1 : ℚ) * 4096 * num * ((hi : ℚ) + 1) ^ (openL.length + rv3) * ((nextMers hi : ℚ) + 1)) /
            (den * ((hi : ℚ) - 1) ^ (openL.length + rv3) * ((nextMers hi : ℚ) - 3)) := by
        field_simp [hden_pos.ne', show (hi : ℚ) - 1 ≠ 0 by linarith, show (nextMers hi : ℚ) - 3 ≠ 0 by linarith]
      rw [h1, div_lt_iff₀ hden_all_pos]
      linarith
    have hcomb := (mul_le_mul_of_nonneg_left hR_ub (by norm_num : (0 : ℚ) ≤ (2 ^ 30 + 1) * 4096)).trans_lt hstrict
    linarith
  | B p yes no ih_yes ih_no =>
    intro chosen lo rv3 num den openL hinv hchk
    dsimp [checkCert] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hchk
    obtain ⟨⟨hlop, hall⟩, ⟨⟨hnd3, hv3_le⟩, hyes⟩, hno⟩ := hchk
    have hinv' := hadvance chosen lo p rv3 num den openL hinv hlop hall
    by_cases hpR : p ∈ R
    · have hp_not_ch : p ∉ chosen := fun hc => by have := hinv'.chosen_lt p hc; omega
      have hfac : (p + 1).factorization 3 = (strip3 9 (strip2 12 (p + 1))).1 :=
        fac3_of_strip23 (Nat.succ_pos p) hnd3
      have hinv_yes : Inv R (insert p chosen) (p + 1)
          (rv3 - (strip3 9 (strip2 12 (p + 1))).1) (num * (p + 1)) (den * p)
          (p :: openL.filter (fun q => (p + 1) % q != 0)) :=
        { sub := Finset.insert_subset hpR hinv'.sub
          v3_eq := by rw [Finset.sum_insert hp_not_ch, hfac]; have := hinv'.v3_eq; omega
          num_eq := by rw [Finset.prod_insert hp_not_ch, hinv'.num_eq]; ring
          den_eq := by rw [Finset.prod_insert hp_not_ch, hinv'.den_eq]; ring
          chosen_lt := fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · omega
            · have := hinv'.chosen_lt x hx; omega
          rem_ge := fun r hr => by
            have hrR := (Finset.mem_sdiff.mp hr).1
            have hrni := (Finset.mem_sdiff.mp hr).2
            have hrnp : r ≠ p := fun h => hrni (Finset.mem_insert.mpr (Or.inl h))
            have hrnc : r ∉ chosen := fun h => hrni (Finset.mem_insert.mpr (Or.inr h))
            have := hinv'.rem_ge r (Finset.mem_sdiff.mpr ⟨hrR, hrnc⟩)
            omega
          open_sub := fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hinv'.open_sub q (List.mem_filter.mp hq).1)
          open_nodup := by
            rw [List.nodup_cons]
            refine ⟨fun hm => hp_not_ch (hinv'.open_sub p (List.mem_filter.mp hm).1),
              hinv'.open_nodup.filter _⟩
          open_free := fun q hq hfree => by
            rcases Finset.mem_insert.mp hq with rfl | hqc
            · exact List.mem_cons_self
            · have hq_in : q ∈ openL :=
                hinv'.open_free q hqc (fun t ht => hfree t (Finset.mem_insert_of_mem ht))
              have hq_ndvd : ¬ q ∣ p + 1 := hfree p (Finset.mem_insert_self _ _)
              have hq_mod : (p + 1) % q ≠ 0 := fun h0 => hq_ndvd (Nat.dvd_of_mod_eq_zero h0)
              exact List.mem_cons_of_mem p (List.mem_filter.mpr ⟨hq_in, by simp [hq_mod]⟩)
          open_cov := fun r hr q hqp hq3 hqr1 hqlt => by
            have hrR := (Finset.mem_sdiff.mp hr).1
            have hrni := (Finset.mem_sdiff.mp hr).2
            have hrnp : r ≠ p := fun h => hrni (Finset.mem_insert.mpr (Or.inl h))
            have hrnc : r ∉ chosen := fun h => hrni (Finset.mem_insert.mpr (Or.inr h))
            by_cases hqp_eq : q = p
            · subst hqp_eq; exact List.mem_cons_self
            · have hqlt' : q < p := by omega
              have hq_in : q ∈ openL := hinv'.open_cov r (Finset.mem_sdiff.mpr ⟨hrR, hrnc⟩) q hqp hq3 hqr1 hqlt'
              have hq_ndvd : ¬ q ∣ p + 1 := fun hqp1 =>
                hrnp (S3 q hqp (by omega) (by simpa using (by omega : q ≠ 3)) r hrR p hpR hqr1 hqp1)
              have hq_mod : (p + 1) % q ≠ 0 := fun h0 => hq_ndvd (Nat.dvd_of_mod_eq_zero h0)
              exact List.mem_cons_of_mem p (List.mem_filter.mpr ⟨hq_in, by simp [hq_mod]⟩) }
      exact ih_yes _ _ _ _ _ _ hinv_yes hyes
    · have hinv_no : Inv R chosen (p + 1) rv3 num den openL :=
        { sub := hinv'.sub
          v3_eq := hinv'.v3_eq
          num_eq := hinv'.num_eq
          den_eq := hinv'.den_eq
          chosen_lt := fun x hx => by have := hinv'.chosen_lt x hx; omega
          rem_ge := fun r hr => by
            have hrR := (Finset.mem_sdiff.mp hr).1
            have hrnp : r ≠ p := fun h => hpR (h ▸ hrR)
            have := hinv'.rem_ge r hr; omega
          open_sub := hinv'.open_sub
          open_nodup := hinv'.open_nodup
          open_free := hinv'.open_free
          open_cov := fun r hr q hqp hq3 hqr1 hqlt => by
            have hqR : q ∈ R := S1 q hqp (by omega) (by simpa using (by omega : q ≠ 3)) r
              (Finset.mem_sdiff.mp hr).1 hqr1
            have hqnp : q ≠ p := fun h => hpR (h ▸ hqR)
            exact hinv'.open_cov r hr q hqp hq3 hqr1 (by omega) }
      exact ih_no _ _ _ _ _ _ hinv_no hno

private theorem strip_six {P : Finset ℕ} {m : ℕ}
    (sub : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 3 ^ 11 * (∏ p ∈ P, p)) :
    (2 ^ m + 1) * 2 ^ 13 * (∏ p ∈ P \ ({7,17,67,83,331,661} : Finset ℕ), (p + 1)) =
      2 ^ (m + 1) * 3 ^ 8 * (∏ p ∈ P \ ({7,17,67,83,331,661} : Finset ℕ), p) := by
  let D : Finset ℕ := {7,17,67,83,331,661}
  have split (f : ℕ → ℕ) : (∏ p ∈ P, f p) = (∏ p ∈ P \ D, f p) * ∏ p ∈ D, f p :=
    (Finset.prod_sdiff (f := f) sub).symm
  have e1 : (∏ p ∈ D, (p + 1)) = 180778493952 := by decide
  have e2 : (∏ p ∈ D, p) = 144786913369 := by decide
  rw [split (fun p => p + 1), split (fun p => p), e1, e2] at E
  apply Nat.eq_of_mul_eq_mul_left (n := 3909246660963) (by decide)
  calc 3909246660963 * ((2 ^ m + 1) * 2 ^ 13 * ∏ p ∈ P \ D, (p + 1))
      = (2 ^ m + 1) * (1 + 3 ^ 11) * ((∏ p ∈ P \ D, (p + 1)) * 180778493952) := by ring
    _ = 2 ^ (m + 1) * 3 ^ 11 * ((∏ p ∈ P \ D, p) * 144786913369) := E
    _ = 3909246660963 * (2 ^ (m + 1) * 3 ^ 8 * ∏ p ∈ P \ D, p) := by ring

end OMA.Gem11ForceEleven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R2.H1 := by
  intro n hn hiff he h5 h64
  by_contra h11_ndvd
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3pf (by norm_num) hs
  rw [he, ha_eq] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨S1, _, _, _, _, _, S7, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (z := 3) (e := 11) (by decide)) E
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by decide) (by decide) (by decide)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by decide) (by decide) (by decide)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by decide) (by decide) 67 g67 (by decide)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by decide) (by decide) 661 g661 (by decide)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by decide) (by decide) 331 g331 (by decide)
  have g7 : 7 ∈ P := S1 7 (by norm_num) (by decide) (by decide) 83 g83 (by decide)
  have hFsub : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  let R := P \ ({7,17,67,83,331,661} : Finset ℕ)
  have hER := OMA.Gem11ForceEleven.strip_six hFsub E
  have hRdvd : ∀ q ∈ R, q ∣ n := fun q hq =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1)
  have hR : ∀ p ∈ R, p.Prime ∧ p ∉ ({2,3,7,17,67,83,331,661} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
    have hprime := (hP p hpP).1
    have hp2 := (hP p hpP).2
    have hp3 : p ≠ 3 := by
      have := (Finset.mem_filter.mp hpP).2; simpa using this
    refine ⟨hprime, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpF ⊢
    tauto
  have h5R : 5 ∈ R := by
    refine Finset.mem_sdiff.mpr ⟨?_, by decide⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩⟩, by decide⟩
  have h11nR : 11 ∉ R := fun h => h11_ndvd (hRdvd 11 h)
  have hR2 : ∀ p ∈ R, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hR p hp).1, fun h => (hR p hp).2 (by simp [h])⟩
  obtain ⟨S1R, _, _, _, _, _, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hR2
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := 8) Nat.prime_three) hER
  have hv3_5 : (5 + 1).factorization 3 = 1 := by
    have : (6 : ℕ) = 2 * 3 ^ 1 := by decide
    rw [show 5 + 1 = 6 by decide, this, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization_pow]; simp
  have hinv0 : OMA.Gem11ForceEleven.Inv R ({5} : Finset ℕ) 13 7 6 5 [5] :=
    { sub := Finset.singleton_subset_iff.mpr h5R
      v3_eq := by simp [hv3_5]
      num_eq := by decide
      den_eq := by decide
      chosen_lt := by decide
      rem_ge := fun r hr => by
        have hrR := (Finset.mem_sdiff.mp hr).1
        have hrnc := (Finset.mem_sdiff.mp hr).2
        have hrp := (hR r hrR).1
        have hrne : r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 7 := by
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; exact (hR r hrR).2 (by simp [h]))
        have hr5 : r ≠ 5 := fun h => hrnc (by simp [h])
        have hr11 : r ≠ 11 := fun h => h11nR (h ▸ hrR)
        by_contra hlt
        have : r < 13 := by omega
        interval_cases r <;> first | exact absurd hrp (by decide) | omega
      open_sub := by decide
      open_nodup := by decide
      open_free := fun q hq _ => by simp at hq; simp [hq]
      open_cov := fun r hr q hqp hq3 hqr1 hqlt => by
        have hrR := (Finset.mem_sdiff.mp hr).1
        have hqR : q ∈ R := S1R q hqp (by omega) (by simpa using (by omega : q ≠ 3)) r hrR hqr1
        have hq7 : q ≠ 7 := fun h => (hR q hqR).2 (by simp [h])
        have hq11 : q ≠ 11 := fun h => h11nR (h ▸ hqR)
        interval_cases q <;> first | exact absurd hqp (by decide) | decide | omega }
  exact OMA.Gem11ForceEleven.checkCert_sound h64 hR h11nR hER _
    ({5} : Finset ℕ) 13 7 6 5 [5] hinv0 OMA.Gem11ForceEleven.theCert_ok
