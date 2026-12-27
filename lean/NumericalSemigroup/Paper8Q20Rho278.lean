import NumericalSemigroup.Paper8Generated
import NumericalSemigroup.GeneralProfileBands

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

open scoped BigOperators
open NumericalSemigroup

namespace Paper8Witnesses.Q20Rho278

/-- Generators of the concrete strong-only witness. -/
def gs : List ℕ := [
  339, 379, 380]

/-- Fast finite lookup tree for the certified Apéry table. -/
def wF : ℕ → ℕ := fun r =>
  if r < 169 then
    if r < 84 then
      if r < 42 then
        if r < 21 then
          if r < 10 then
            if r < 5 then
              if r < 2 then
                if r < 1 then
                  0
                else
                  6781
              else
                if r < 3 then
                  6443
                else
                  if r < 4 then
                    6444
                  else
                    6445
            else
              if r < 7 then
                if r < 6 then
                  6446
                else
                  6447
              else
                if r < 8 then
                  6448
                else
                  if r < 9 then
                    6449
                  else
                    6450
          else
            if r < 15 then
              if r < 12 then
                if r < 11 then
                  6451
                else
                  6452
              else
                if r < 13 then
                  6453
                else
                  if r < 14 then
                    6454
                  else
                    6455
            else
              if r < 18 then
                if r < 16 then
                  6456
                else
                  if r < 17 then
                    6457
                  else
                    6458
              else
                if r < 19 then
                  6459
                else
                  if r < 20 then
                    6460
                  else
                    6800
        else
          if r < 31 then
            if r < 26 then
              if r < 23 then
                if r < 22 then
                  3411
                else
                  3412
              else
                if r < 24 then
                  3413
                else
                  if r < 25 then
                    3414
                  else
                    3415
            else
              if r < 28 then
                if r < 27 then
                  3416
                else
                  3417
              else
                if r < 29 then
                  3418
                else
                  if r < 30 then
                    3419
                  else
                    3420
          else
            if r < 36 then
              if r < 33 then
                if r < 32 then
                  6811
                else
                  6812
              else
                if r < 34 then
                  6813
                else
                  if r < 35 then
                    6814
                  else
                    6815
            else
              if r < 39 then
                if r < 37 then
                  6816
                else
                  if r < 38 then
                    6817
                  else
                    6818
              else
                if r < 40 then
                  6819
                else
                  if r < 41 then
                    379
                  else
                    380
      else
        if r < 63 then
          if r < 52 then
            if r < 47 then
              if r < 44 then
                if r < 43 then
                  6822
                else
                  6823
              else
                if r < 45 then
                  6824
                else
                  if r < 46 then
                    6825
                  else
                    6826
            else
              if r < 49 then
                if r < 48 then
                  6827
                else
                  6828
              else
                if r < 50 then
                  6829
                else
                  if r < 51 then
                    6830
                  else
                    6831
          else
            if r < 57 then
              if r < 54 then
                if r < 53 then
                  6832
                else
                  6833
              else
                if r < 55 then
                  6834
                else
                  if r < 56 then
                    6835
                  else
                    6836
            else
              if r < 60 then
                if r < 58 then
                  6837
                else
                  if r < 59 then
                    6838
                  else
                    6839
              else
                if r < 61 then
                  6840
                else
                  if r < 62 then
                    3790
                  else
                    3791
        else
          if r < 73 then
            if r < 68 then
              if r < 65 then
                if r < 64 then
                  3792
                else
                  3793
              else
                if r < 66 then
                  3794
                else
                  if r < 67 then
                    3795
                  else
                    3796
            else
              if r < 70 then
                if r < 69 then
                  3797
                else
                  3798
              else
                if r < 71 then
                  3799
                else
                  if r < 72 then
                    3800
                  else
                    6513
          else
            if r < 78 then
              if r < 75 then
                if r < 74 then
                  6514
                else
                  6515
              else
                if r < 76 then
                  6516
                else
                  if r < 77 then
                    6517
                  else
                    6518
            else
              if r < 81 then
                if r < 79 then
                  6519
                else
                  if r < 80 then
                    6520
                  else
                    758
              else
                if r < 82 then
                  759
                else
                  if r < 83 then
                    760
                  else
                    6524
    else
      if r < 126 then
        if r < 105 then
          if r < 94 then
            if r < 89 then
              if r < 86 then
                if r < 85 then
                  6525
                else
                  6526
              else
                if r < 87 then
                  6527
                else
                  if r < 88 then
                    6528
                  else
                    6529
            else
              if r < 91 then
                if r < 90 then
                  6530
                else
                  6531
              else
                if r < 92 then
                  6532
                else
                  if r < 93 then
                    6533
                  else
                    6534
          else
            if r < 99 then
              if r < 96 then
                if r < 95 then
                  6535
                else
                  6536
              else
                if r < 97 then
                  6537
                else
                  if r < 98 then
                    6538
                  else
                    6539
            else
              if r < 102 then
                if r < 100 then
                  6540
                else
                  if r < 101 then
                    6541
                  else
                    4169
              else
                if r < 103 then
                  4170
                else
                  if r < 104 then
                    4171
                  else
                    4172
        else
          if r < 115 then
            if r < 110 then
              if r < 107 then
                if r < 106 then
                  4173
                else
                  4174
              else
                if r < 108 then
                  4175
                else
                  if r < 109 then
                    4176
                  else
                    4177
            else
              if r < 112 then
                if r < 111 then
                  4178
                else
                  4179
              else
                if r < 113 then
                  4180
                else
                  if r < 114 then
                    6554
                  else
                    6555
          else
            if r < 120 then
              if r < 117 then
                if r < 116 then
                  6556
                else
                  6557
              else
                if r < 118 then
                  6558
                else
                  if r < 119 then
                    6559
                  else
                    6560
            else
              if r < 123 then
                if r < 121 then
                  1137
                else
                  if r < 122 then
                    1138
                  else
                    1139
              else
                if r < 124 then
                  1140
                else
                  if r < 125 then
                    6565
                  else
                    6566
      else
        if r < 147 then
          if r < 136 then
            if r < 131 then
              if r < 128 then
                if r < 127 then
                  6567
                else
                  6568
              else
                if r < 129 then
                  6569
                else
                  if r < 130 then
                    6570
                  else
                    6571
            else
              if r < 133 then
                if r < 132 then
                  6572
                else
                  6573
              else
                if r < 134 then
                  6574
                else
                  if r < 135 then
                    6575
                  else
                    6576
          else
            if r < 141 then
              if r < 138 then
                if r < 137 then
                  6577
                else
                  6578
              else
                if r < 139 then
                  6579
                else
                  if r < 140 then
                    6580
                  else
                    6581
            else
              if r < 144 then
                if r < 142 then
                  4548
                else
                  if r < 143 then
                    4549
                  else
                    4550
              else
                if r < 145 then
                  4551
                else
                  if r < 146 then
                    4552
                  else
                    4553
        else
          if r < 158 then
            if r < 152 then
              if r < 149 then
                if r < 148 then
                  4554
                else
                  4555
              else
                if r < 150 then
                  4556
                else
                  if r < 151 then
                    4557
                  else
                    4558
            else
              if r < 155 then
                if r < 153 then
                  4559
                else
                  if r < 154 then
                    4560
                  else
                    6595
              else
                if r < 156 then
                  6596
                else
                  if r < 157 then
                    6597
                  else
                    6598
          else
            if r < 163 then
              if r < 160 then
                if r < 159 then
                  6599
                else
                  6600
              else
                if r < 161 then
                  1516
                else
                  if r < 162 then
                    1517
                  else
                    1518
            else
              if r < 166 then
                if r < 164 then
                  1519
                else
                  if r < 165 then
                    1520
                  else
                    6606
              else
                if r < 167 then
                  6607
                else
                  if r < 168 then
                    6608
                  else
                    6609
  else
    if r < 254 then
      if r < 211 then
        if r < 190 then
          if r < 179 then
            if r < 174 then
              if r < 171 then
                if r < 170 then
                  6610
                else
                  6611
              else
                if r < 172 then
                  6612
                else
                  if r < 173 then
                    6613
                  else
                    6614
            else
              if r < 176 then
                if r < 175 then
                  6615
                else
                  6616
              else
                if r < 177 then
                  6617
                else
                  if r < 178 then
                    6618
                  else
                    6619
          else
            if r < 184 then
              if r < 181 then
                if r < 180 then
                  6620
                else
                  6621
              else
                if r < 182 then
                  4927
                else
                  if r < 183 then
                    4928
                  else
                    4929
            else
              if r < 187 then
                if r < 185 then
                  4930
                else
                  if r < 186 then
                    4931
                  else
                    4932
              else
                if r < 188 then
                  4933
                else
                  if r < 189 then
                    4934
                  else
                    4935
        else
          if r < 200 then
            if r < 195 then
              if r < 192 then
                if r < 191 then
                  4936
                else
                  4937
              else
                if r < 193 then
                  4938
                else
                  if r < 194 then
                    4939
                  else
                    4940
            else
              if r < 197 then
                if r < 196 then
                  6636
                else
                  6637
              else
                if r < 198 then
                  6638
                else
                  if r < 199 then
                    6639
                  else
                    6640
          else
            if r < 205 then
              if r < 202 then
                if r < 201 then
                  1895
                else
                  1896
              else
                if r < 203 then
                  1897
                else
                  if r < 204 then
                    1898
                  else
                    1899
            else
              if r < 208 then
                if r < 206 then
                  1900
                else
                  if r < 207 then
                    6647
                  else
                    6648
              else
                if r < 209 then
                  6649
                else
                  if r < 210 then
                    6650
                  else
                    6651
      else
        if r < 232 then
          if r < 221 then
            if r < 216 then
              if r < 213 then
                if r < 212 then
                  6652
                else
                  6653
              else
                if r < 214 then
                  6654
                else
                  if r < 215 then
                    6655
                  else
                    6656
            else
              if r < 218 then
                if r < 217 then
                  6657
                else
                  6658
              else
                if r < 219 then
                  6659
                else
                  if r < 220 then
                    6660
                  else
                    6661
          else
            if r < 226 then
              if r < 223 then
                if r < 222 then
                  5306
                else
                  5307
              else
                if r < 224 then
                  5308
                else
                  if r < 225 then
                    5309
                  else
                    5310
            else
              if r < 229 then
                if r < 227 then
                  5311
                else
                  if r < 228 then
                    5312
                  else
                    5313
              else
                if r < 230 then
                  5314
                else
                  if r < 231 then
                    5315
                  else
                    5316
        else
          if r < 243 then
            if r < 237 then
              if r < 234 then
                if r < 233 then
                  5317
                else
                  5318
              else
                if r < 235 then
                  5319
                else
                  if r < 236 then
                    5320
                  else
                    6677
            else
              if r < 240 then
                if r < 238 then
                  6678
                else
                  if r < 239 then
                    6679
                  else
                    6680
              else
                if r < 241 then
                  2274
                else
                  if r < 242 then
                    2275
                  else
                    2276
          else
            if r < 248 then
              if r < 245 then
                if r < 244 then
                  2277
                else
                  2278
              else
                if r < 246 then
                  2279
                else
                  if r < 247 then
                    2280
                  else
                    6688
            else
              if r < 251 then
                if r < 249 then
                  6689
                else
                  if r < 250 then
                    6690
                  else
                    6691
              else
                if r < 252 then
                  6692
                else
                  if r < 253 then
                    6693
                  else
                    6694
    else
      if r < 296 then
        if r < 275 then
          if r < 264 then
            if r < 259 then
              if r < 256 then
                if r < 255 then
                  6695
                else
                  6696
              else
                if r < 257 then
                  6697
                else
                  if r < 258 then
                    6698
                  else
                    6699
            else
              if r < 261 then
                if r < 260 then
                  6700
                else
                  6701
              else
                if r < 262 then
                  5685
                else
                  if r < 263 then
                    5686
                  else
                    5687
          else
            if r < 269 then
              if r < 266 then
                if r < 265 then
                  5688
                else
                  5689
              else
                if r < 267 then
                  5690
                else
                  if r < 268 then
                    5691
                  else
                    5692
            else
              if r < 272 then
                if r < 270 then
                  5693
                else
                  if r < 271 then
                    5694
                  else
                    5695
              else
                if r < 273 then
                  5696
                else
                  if r < 274 then
                    5697
                  else
                    5698
        else
          if r < 285 then
            if r < 280 then
              if r < 277 then
                if r < 276 then
                  5699
                else
                  5700
              else
                if r < 278 then
                  6718
                else
                  if r < 279 then
                    6719
                  else
                    6720
            else
              if r < 282 then
                if r < 281 then
                  2653
                else
                  2654
              else
                if r < 283 then
                  2655
                else
                  if r < 284 then
                    2656
                  else
                    2657
          else
            if r < 290 then
              if r < 287 then
                if r < 286 then
                  2658
                else
                  2659
              else
                if r < 288 then
                  2660
                else
                  if r < 289 then
                    6729
                  else
                    6730
            else
              if r < 293 then
                if r < 291 then
                  6731
                else
                  if r < 292 then
                    6732
                  else
                    6733
              else
                if r < 294 then
                  6734
                else
                  if r < 295 then
                    6735
                  else
                    6736
      else
        if r < 317 then
          if r < 306 then
            if r < 301 then
              if r < 298 then
                if r < 297 then
                  6737
                else
                  6738
              else
                if r < 299 then
                  6739
                else
                  if r < 300 then
                    6740
                  else
                    6741
            else
              if r < 303 then
                if r < 302 then
                  6064
                else
                  6065
              else
                if r < 304 then
                  6066
                else
                  if r < 305 then
                    6067
                  else
                    6068
          else
            if r < 311 then
              if r < 308 then
                if r < 307 then
                  6069
                else
                  6070
              else
                if r < 309 then
                  6071
                else
                  if r < 310 then
                    6072
                  else
                    6073
            else
              if r < 314 then
                if r < 312 then
                  6074
                else
                  if r < 313 then
                    6075
                  else
                    6076
              else
                if r < 315 then
                  6077
                else
                  if r < 316 then
                    6078
                  else
                    6079
        else
          if r < 328 then
            if r < 322 then
              if r < 319 then
                if r < 318 then
                  6080
                else
                  6759
              else
                if r < 320 then
                  6760
                else
                  if r < 321 then
                    3032
                  else
                    3033
            else
              if r < 325 then
                if r < 323 then
                  3034
                else
                  if r < 324 then
                    3035
                  else
                    3036
              else
                if r < 326 then
                  3037
                else
                  if r < 327 then
                    3038
                  else
                    3039
          else
            if r < 333 then
              if r < 330 then
                if r < 329 then
                  3040
                else
                  6770
              else
                if r < 331 then
                  6771
                else
                  if r < 332 then
                    6772
                  else
                    6773
            else
              if r < 336 then
                if r < 334 then
                  6774
                else
                  if r < 335 then
                    6775
                  else
                    6776
              else
                if r < 337 then
                  6777
                else
                  if r < 338 then
                    6778
                  else
                    6779

/-- The same table as a list, used by `checkApery`. -/
def wL : List ℕ := List.ofFn (fun i : Fin 339 => wF i)

/-- Generator-list representations for table entries below the conductor. -/
def reps : List (List ℕ) := [
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379],
  [
    380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379],
  [
    379, 380],
  [
    380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379],
  [
    379, 379, 380],
  [
    379, 380, 380],
  [
    380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379],
  [
    379, 379, 379, 380],
  [
    379, 379, 380, 380],
  [
    379, 380, 380, 380],
  [
    380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 380],
  [
    379, 379, 379, 380, 380],
  [
    379, 379, 380, 380, 380],
  [
    379, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [
    379, 379, 379, 379, 379, 379, 379, 379],
  [
    379, 379, 379, 379, 379, 379, 379, 380],
  [
    379, 379, 379, 379, 379, 379, 380, 380],
  [
    379, 379, 379, 379, 379, 380, 380, 380],
  [
    379, 379, 379, 379, 380, 380, 380, 380],
  [
    379, 379, 379, 380, 380, 380, 380, 380],
  [
    379, 379, 380, 380, 380, 380, 380, 380],
  [
    379, 380, 380, 380, 380, 380, 380, 380],
  [
    380, 380, 380, 380, 380, 380, 380, 380],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]

/-- The concrete data, checked entirely by Lean's kernel. -/
def data : GeneratedData where
  m := 339
  gs := gs
  C := 6502
  wL := wL
  wF := wF
  reps := reps
  hm := by norm_num
  h2 := by norm_num
  hgs := by decide
  hmem := by decide
  hC := by norm_num
  hmC := by norm_num
  hcheck := by decide
  hw := by
    intro r hr
    simpa only [wL] using (getD_ofFn_nat wF 339 r hr).symm
  hgap := by decide

lemma mult : data.NS.mult = 339 := data.mult
lemma conductor : data.NS.conductor = 6502 := data.conductor
lemma q : data.NS.q = 20 := by rw [data.q]; decide
lemma rho : data.NS.rho = 278 := by rw [data.rho]; decide

lemma Pleft : data.NS.Pleft = {339, 379, 380} := by
  rw [data.Pleft_eq (by decide) (by decide)]
  decide

lemma Pleft_card : data.NS.Pleft.card = 3 := by rw [Pleft]; decide

lemma concentrated : Paper5StrongFail.IsConcentrated data.NS := by
  apply data.isConcentrated (by decide) (by decide)
  rw [rho]
  decide

lemma L_card : data.NS.L.card = 1198 := by
  rw [data.L_card]
  decide

lemma dq_card : data.NS.dq = 190 := by
  rw [data.dq]
  decide

lemma W0 : data.NS.W0 = 72 := by
  unfold NumericalSemigroup.NS.W0
  rw [Pleft_card, L_card, q, dq_card, rho]
  norm_num

lemma Phi : FinalConditional.Phi 20 3 = -201 := by
  rw [GeneralProfileBands.Phi_closed_form 20 3 (by norm_num)]
  decide

lemma strong_defect : data.NS.W0 - (data.NS.rho : ℤ) -
    FinalConditional.Phi 20 3 = -5 := by
  rw [W0, rho, Phi]
  norm_num

lemma strong_only : FinalConditional.Phi 20 3 ≤ data.NS.W0 ∧
    data.NS.W0 - (data.NS.rho : ℤ) < FinalConditional.Phi 20 3 := by
  rw [W0, rho, Phi]
  norm_num

end Paper8Witnesses.Q20Rho278
