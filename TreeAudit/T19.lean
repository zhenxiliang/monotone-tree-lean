import TreeAudit.T19Part00
import TreeAudit.T19Part01
import TreeAudit.T19Part02
import TreeAudit.T19Part03
import TreeAudit.T19Part04
import TreeAudit.T19Part05
import TreeAudit.T19Part06
import TreeAudit.T19Part07
import TreeAudit.T19Part08
import TreeAudit.T19Part09
import TreeAudit.T19Part10
import TreeAudit.T19Part11
import TreeAudit.T19Part12
import TreeAudit.T19Part13
import TreeAudit.T19Part14
import TreeAudit.T19Part15
import TreeAudit.T19Part16
import TreeAudit.T19Part17
import TreeAudit.T19Part18
import TreeAudit.T19Part19
import TreeAudit.T19Part20
import TreeAudit.T19Part21
import TreeAudit.T19Part22
import TreeAudit.T19Part23
import TreeAudit.T19Part24
import TreeAudit.T19Part25
import TreeAudit.T19Part26
import TreeAudit.T19Part27
import TreeAudit.T19Part28
import TreeAudit.T19Part29
import TreeAudit.T19Part30
import TreeAudit.T19Part31
import TreeAudit.BlockSound

/-!
Discharge all 1,024 ranges of 1,024 indices by reduction in the kernel.
This includes the sentinel and the extension output at every leaf.
-/
namespace TreeAudit.T19
open BlockCheck T19Data T19Checks Tables
set_option maxHeartbeats 5000000

private theorem block0 (j : ℕ) (lo : 0 ≤ j) (hi : j < 32) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31

private theorem block1 (j : ℕ) (lo : 32 ≤ j) (hi : j < 64) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63

private theorem block2 (j : ℕ) (lo : 64 ≤ j) (hi : j < 96) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95

private theorem block3 (j : ℕ) (lo : 96 ≤ j) (hi : j < 128) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127

private theorem block4 (j : ℕ) (lo : 128 ≤ j) (hi : j < 160) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c128
  · exact c129
  · exact c130
  · exact c131
  · exact c132
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140
  · exact c141
  · exact c142
  · exact c143
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
  · exact c150
  · exact c151
  · exact c152
  · exact c153
  · exact c154
  · exact c155
  · exact c156
  · exact c157
  · exact c158
  · exact c159

private theorem block5 (j : ℕ) (lo : 160 ≤ j) (hi : j < 192) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c160
  · exact c161
  · exact c162
  · exact c163
  · exact c164
  · exact c165
  · exact c166
  · exact c167
  · exact c168
  · exact c169
  · exact c170
  · exact c171
  · exact c172
  · exact c173
  · exact c174
  · exact c175
  · exact c176
  · exact c177
  · exact c178
  · exact c179
  · exact c180
  · exact c181
  · exact c182
  · exact c183
  · exact c184
  · exact c185
  · exact c186
  · exact c187
  · exact c188
  · exact c189
  · exact c190
  · exact c191

private theorem block6 (j : ℕ) (lo : 192 ≤ j) (hi : j < 224) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c192
  · exact c193
  · exact c194
  · exact c195
  · exact c196
  · exact c197
  · exact c198
  · exact c199
  · exact c200
  · exact c201
  · exact c202
  · exact c203
  · exact c204
  · exact c205
  · exact c206
  · exact c207
  · exact c208
  · exact c209
  · exact c210
  · exact c211
  · exact c212
  · exact c213
  · exact c214
  · exact c215
  · exact c216
  · exact c217
  · exact c218
  · exact c219
  · exact c220
  · exact c221
  · exact c222
  · exact c223

private theorem block7 (j : ℕ) (lo : 224 ≤ j) (hi : j < 256) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c224
  · exact c225
  · exact c226
  · exact c227
  · exact c228
  · exact c229
  · exact c230
  · exact c231
  · exact c232
  · exact c233
  · exact c234
  · exact c235
  · exact c236
  · exact c237
  · exact c238
  · exact c239
  · exact c240
  · exact c241
  · exact c242
  · exact c243
  · exact c244
  · exact c245
  · exact c246
  · exact c247
  · exact c248
  · exact c249
  · exact c250
  · exact c251
  · exact c252
  · exact c253
  · exact c254
  · exact c255

private theorem block8 (j : ℕ) (lo : 256 ≤ j) (hi : j < 288) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c256
  · exact c257
  · exact c258
  · exact c259
  · exact c260
  · exact c261
  · exact c262
  · exact c263
  · exact c264
  · exact c265
  · exact c266
  · exact c267
  · exact c268
  · exact c269
  · exact c270
  · exact c271
  · exact c272
  · exact c273
  · exact c274
  · exact c275
  · exact c276
  · exact c277
  · exact c278
  · exact c279
  · exact c280
  · exact c281
  · exact c282
  · exact c283
  · exact c284
  · exact c285
  · exact c286
  · exact c287

private theorem block9 (j : ℕ) (lo : 288 ≤ j) (hi : j < 320) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c288
  · exact c289
  · exact c290
  · exact c291
  · exact c292
  · exact c293
  · exact c294
  · exact c295
  · exact c296
  · exact c297
  · exact c298
  · exact c299
  · exact c300
  · exact c301
  · exact c302
  · exact c303
  · exact c304
  · exact c305
  · exact c306
  · exact c307
  · exact c308
  · exact c309
  · exact c310
  · exact c311
  · exact c312
  · exact c313
  · exact c314
  · exact c315
  · exact c316
  · exact c317
  · exact c318
  · exact c319

private theorem block10 (j : ℕ) (lo : 320 ≤ j) (hi : j < 352) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c320
  · exact c321
  · exact c322
  · exact c323
  · exact c324
  · exact c325
  · exact c326
  · exact c327
  · exact c328
  · exact c329
  · exact c330
  · exact c331
  · exact c332
  · exact c333
  · exact c334
  · exact c335
  · exact c336
  · exact c337
  · exact c338
  · exact c339
  · exact c340
  · exact c341
  · exact c342
  · exact c343
  · exact c344
  · exact c345
  · exact c346
  · exact c347
  · exact c348
  · exact c349
  · exact c350
  · exact c351

private theorem block11 (j : ℕ) (lo : 352 ≤ j) (hi : j < 384) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c352
  · exact c353
  · exact c354
  · exact c355
  · exact c356
  · exact c357
  · exact c358
  · exact c359
  · exact c360
  · exact c361
  · exact c362
  · exact c363
  · exact c364
  · exact c365
  · exact c366
  · exact c367
  · exact c368
  · exact c369
  · exact c370
  · exact c371
  · exact c372
  · exact c373
  · exact c374
  · exact c375
  · exact c376
  · exact c377
  · exact c378
  · exact c379
  · exact c380
  · exact c381
  · exact c382
  · exact c383

private theorem block12 (j : ℕ) (lo : 384 ≤ j) (hi : j < 416) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c384
  · exact c385
  · exact c386
  · exact c387
  · exact c388
  · exact c389
  · exact c390
  · exact c391
  · exact c392
  · exact c393
  · exact c394
  · exact c395
  · exact c396
  · exact c397
  · exact c398
  · exact c399
  · exact c400
  · exact c401
  · exact c402
  · exact c403
  · exact c404
  · exact c405
  · exact c406
  · exact c407
  · exact c408
  · exact c409
  · exact c410
  · exact c411
  · exact c412
  · exact c413
  · exact c414
  · exact c415

private theorem block13 (j : ℕ) (lo : 416 ≤ j) (hi : j < 448) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c416
  · exact c417
  · exact c418
  · exact c419
  · exact c420
  · exact c421
  · exact c422
  · exact c423
  · exact c424
  · exact c425
  · exact c426
  · exact c427
  · exact c428
  · exact c429
  · exact c430
  · exact c431
  · exact c432
  · exact c433
  · exact c434
  · exact c435
  · exact c436
  · exact c437
  · exact c438
  · exact c439
  · exact c440
  · exact c441
  · exact c442
  · exact c443
  · exact c444
  · exact c445
  · exact c446
  · exact c447

private theorem block14 (j : ℕ) (lo : 448 ≤ j) (hi : j < 480) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c448
  · exact c449
  · exact c450
  · exact c451
  · exact c452
  · exact c453
  · exact c454
  · exact c455
  · exact c456
  · exact c457
  · exact c458
  · exact c459
  · exact c460
  · exact c461
  · exact c462
  · exact c463
  · exact c464
  · exact c465
  · exact c466
  · exact c467
  · exact c468
  · exact c469
  · exact c470
  · exact c471
  · exact c472
  · exact c473
  · exact c474
  · exact c475
  · exact c476
  · exact c477
  · exact c478
  · exact c479

private theorem block15 (j : ℕ) (lo : 480 ≤ j) (hi : j < 512) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c480
  · exact c481
  · exact c482
  · exact c483
  · exact c484
  · exact c485
  · exact c486
  · exact c487
  · exact c488
  · exact c489
  · exact c490
  · exact c491
  · exact c492
  · exact c493
  · exact c494
  · exact c495
  · exact c496
  · exact c497
  · exact c498
  · exact c499
  · exact c500
  · exact c501
  · exact c502
  · exact c503
  · exact c504
  · exact c505
  · exact c506
  · exact c507
  · exact c508
  · exact c509
  · exact c510
  · exact c511

private theorem block16 (j : ℕ) (lo : 512 ≤ j) (hi : j < 544) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c512
  · exact c513
  · exact c514
  · exact c515
  · exact c516
  · exact c517
  · exact c518
  · exact c519
  · exact c520
  · exact c521
  · exact c522
  · exact c523
  · exact c524
  · exact c525
  · exact c526
  · exact c527
  · exact c528
  · exact c529
  · exact c530
  · exact c531
  · exact c532
  · exact c533
  · exact c534
  · exact c535
  · exact c536
  · exact c537
  · exact c538
  · exact c539
  · exact c540
  · exact c541
  · exact c542
  · exact c543

private theorem block17 (j : ℕ) (lo : 544 ≤ j) (hi : j < 576) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c544
  · exact c545
  · exact c546
  · exact c547
  · exact c548
  · exact c549
  · exact c550
  · exact c551
  · exact c552
  · exact c553
  · exact c554
  · exact c555
  · exact c556
  · exact c557
  · exact c558
  · exact c559
  · exact c560
  · exact c561
  · exact c562
  · exact c563
  · exact c564
  · exact c565
  · exact c566
  · exact c567
  · exact c568
  · exact c569
  · exact c570
  · exact c571
  · exact c572
  · exact c573
  · exact c574
  · exact c575

private theorem block18 (j : ℕ) (lo : 576 ≤ j) (hi : j < 608) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c576
  · exact c577
  · exact c578
  · exact c579
  · exact c580
  · exact c581
  · exact c582
  · exact c583
  · exact c584
  · exact c585
  · exact c586
  · exact c587
  · exact c588
  · exact c589
  · exact c590
  · exact c591
  · exact c592
  · exact c593
  · exact c594
  · exact c595
  · exact c596
  · exact c597
  · exact c598
  · exact c599
  · exact c600
  · exact c601
  · exact c602
  · exact c603
  · exact c604
  · exact c605
  · exact c606
  · exact c607

private theorem block19 (j : ℕ) (lo : 608 ≤ j) (hi : j < 640) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c608
  · exact c609
  · exact c610
  · exact c611
  · exact c612
  · exact c613
  · exact c614
  · exact c615
  · exact c616
  · exact c617
  · exact c618
  · exact c619
  · exact c620
  · exact c621
  · exact c622
  · exact c623
  · exact c624
  · exact c625
  · exact c626
  · exact c627
  · exact c628
  · exact c629
  · exact c630
  · exact c631
  · exact c632
  · exact c633
  · exact c634
  · exact c635
  · exact c636
  · exact c637
  · exact c638
  · exact c639

private theorem block20 (j : ℕ) (lo : 640 ≤ j) (hi : j < 672) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c640
  · exact c641
  · exact c642
  · exact c643
  · exact c644
  · exact c645
  · exact c646
  · exact c647
  · exact c648
  · exact c649
  · exact c650
  · exact c651
  · exact c652
  · exact c653
  · exact c654
  · exact c655
  · exact c656
  · exact c657
  · exact c658
  · exact c659
  · exact c660
  · exact c661
  · exact c662
  · exact c663
  · exact c664
  · exact c665
  · exact c666
  · exact c667
  · exact c668
  · exact c669
  · exact c670
  · exact c671

private theorem block21 (j : ℕ) (lo : 672 ≤ j) (hi : j < 704) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c672
  · exact c673
  · exact c674
  · exact c675
  · exact c676
  · exact c677
  · exact c678
  · exact c679
  · exact c680
  · exact c681
  · exact c682
  · exact c683
  · exact c684
  · exact c685
  · exact c686
  · exact c687
  · exact c688
  · exact c689
  · exact c690
  · exact c691
  · exact c692
  · exact c693
  · exact c694
  · exact c695
  · exact c696
  · exact c697
  · exact c698
  · exact c699
  · exact c700
  · exact c701
  · exact c702
  · exact c703

private theorem block22 (j : ℕ) (lo : 704 ≤ j) (hi : j < 736) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c704
  · exact c705
  · exact c706
  · exact c707
  · exact c708
  · exact c709
  · exact c710
  · exact c711
  · exact c712
  · exact c713
  · exact c714
  · exact c715
  · exact c716
  · exact c717
  · exact c718
  · exact c719
  · exact c720
  · exact c721
  · exact c722
  · exact c723
  · exact c724
  · exact c725
  · exact c726
  · exact c727
  · exact c728
  · exact c729
  · exact c730
  · exact c731
  · exact c732
  · exact c733
  · exact c734
  · exact c735

private theorem block23 (j : ℕ) (lo : 736 ≤ j) (hi : j < 768) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c736
  · exact c737
  · exact c738
  · exact c739
  · exact c740
  · exact c741
  · exact c742
  · exact c743
  · exact c744
  · exact c745
  · exact c746
  · exact c747
  · exact c748
  · exact c749
  · exact c750
  · exact c751
  · exact c752
  · exact c753
  · exact c754
  · exact c755
  · exact c756
  · exact c757
  · exact c758
  · exact c759
  · exact c760
  · exact c761
  · exact c762
  · exact c763
  · exact c764
  · exact c765
  · exact c766
  · exact c767

private theorem block24 (j : ℕ) (lo : 768 ≤ j) (hi : j < 800) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c768
  · exact c769
  · exact c770
  · exact c771
  · exact c772
  · exact c773
  · exact c774
  · exact c775
  · exact c776
  · exact c777
  · exact c778
  · exact c779
  · exact c780
  · exact c781
  · exact c782
  · exact c783
  · exact c784
  · exact c785
  · exact c786
  · exact c787
  · exact c788
  · exact c789
  · exact c790
  · exact c791
  · exact c792
  · exact c793
  · exact c794
  · exact c795
  · exact c796
  · exact c797
  · exact c798
  · exact c799

private theorem block25 (j : ℕ) (lo : 800 ≤ j) (hi : j < 832) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c800
  · exact c801
  · exact c802
  · exact c803
  · exact c804
  · exact c805
  · exact c806
  · exact c807
  · exact c808
  · exact c809
  · exact c810
  · exact c811
  · exact c812
  · exact c813
  · exact c814
  · exact c815
  · exact c816
  · exact c817
  · exact c818
  · exact c819
  · exact c820
  · exact c821
  · exact c822
  · exact c823
  · exact c824
  · exact c825
  · exact c826
  · exact c827
  · exact c828
  · exact c829
  · exact c830
  · exact c831

private theorem block26 (j : ℕ) (lo : 832 ≤ j) (hi : j < 864) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c832
  · exact c833
  · exact c834
  · exact c835
  · exact c836
  · exact c837
  · exact c838
  · exact c839
  · exact c840
  · exact c841
  · exact c842
  · exact c843
  · exact c844
  · exact c845
  · exact c846
  · exact c847
  · exact c848
  · exact c849
  · exact c850
  · exact c851
  · exact c852
  · exact c853
  · exact c854
  · exact c855
  · exact c856
  · exact c857
  · exact c858
  · exact c859
  · exact c860
  · exact c861
  · exact c862
  · exact c863

private theorem block27 (j : ℕ) (lo : 864 ≤ j) (hi : j < 896) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c864
  · exact c865
  · exact c866
  · exact c867
  · exact c868
  · exact c869
  · exact c870
  · exact c871
  · exact c872
  · exact c873
  · exact c874
  · exact c875
  · exact c876
  · exact c877
  · exact c878
  · exact c879
  · exact c880
  · exact c881
  · exact c882
  · exact c883
  · exact c884
  · exact c885
  · exact c886
  · exact c887
  · exact c888
  · exact c889
  · exact c890
  · exact c891
  · exact c892
  · exact c893
  · exact c894
  · exact c895

private theorem block28 (j : ℕ) (lo : 896 ≤ j) (hi : j < 928) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c896
  · exact c897
  · exact c898
  · exact c899
  · exact c900
  · exact c901
  · exact c902
  · exact c903
  · exact c904
  · exact c905
  · exact c906
  · exact c907
  · exact c908
  · exact c909
  · exact c910
  · exact c911
  · exact c912
  · exact c913
  · exact c914
  · exact c915
  · exact c916
  · exact c917
  · exact c918
  · exact c919
  · exact c920
  · exact c921
  · exact c922
  · exact c923
  · exact c924
  · exact c925
  · exact c926
  · exact c927

private theorem block29 (j : ℕ) (lo : 928 ≤ j) (hi : j < 960) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c928
  · exact c929
  · exact c930
  · exact c931
  · exact c932
  · exact c933
  · exact c934
  · exact c935
  · exact c936
  · exact c937
  · exact c938
  · exact c939
  · exact c940
  · exact c941
  · exact c942
  · exact c943
  · exact c944
  · exact c945
  · exact c946
  · exact c947
  · exact c948
  · exact c949
  · exact c950
  · exact c951
  · exact c952
  · exact c953
  · exact c954
  · exact c955
  · exact c956
  · exact c957
  · exact c958
  · exact c959

private theorem block30 (j : ℕ) (lo : 960 ≤ j) (hi : j < 992) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c960
  · exact c961
  · exact c962
  · exact c963
  · exact c964
  · exact c965
  · exact c966
  · exact c967
  · exact c968
  · exact c969
  · exact c970
  · exact c971
  · exact c972
  · exact c973
  · exact c974
  · exact c975
  · exact c976
  · exact c977
  · exact c978
  · exact c979
  · exact c980
  · exact c981
  · exact c982
  · exact c983
  · exact c984
  · exact c985
  · exact c986
  · exact c987
  · exact c988
  · exact c989
  · exact c990
  · exact c991

private theorem block31 (j : ℕ) (lo : 992 ≤ j) (hi : j < 1024) :
    chunk 26 19 raw j = true := by
  interval_cases j
  · exact c992
  · exact c993
  · exact c994
  · exact c995
  · exact c996
  · exact c997
  · exact c998
  · exact c999
  · exact c1000
  · exact c1001
  · exact c1002
  · exact c1003
  · exact c1004
  · exact c1005
  · exact c1006
  · exact c1007
  · exact c1008
  · exact c1009
  · exact c1010
  · exact c1011
  · exact c1012
  · exact c1013
  · exact c1014
  · exact c1015
  · exact c1016
  · exact c1017
  · exact c1018
  · exact c1019
  · exact c1020
  · exact c1021
  · exact c1022
  · exact c1023

theorem valid : Good 26 19 raw := by
  apply chunks_suffice (k:=1024) (by decide)
  intro j hj
  have lt : j / 32 < 32 := by omega
  generalize h : j / 32 = x at lt
  interval_cases x
  · exact block0 j (by omega) (by omega)
  · exact block1 j (by omega) (by omega)
  · exact block2 j (by omega) (by omega)
  · exact block3 j (by omega) (by omega)
  · exact block4 j (by omega) (by omega)
  · exact block5 j (by omega) (by omega)
  · exact block6 j (by omega) (by omega)
  · exact block7 j (by omega) (by omega)
  · exact block8 j (by omega) (by omega)
  · exact block9 j (by omega) (by omega)
  · exact block10 j (by omega) (by omega)
  · exact block11 j (by omega) (by omega)
  · exact block12 j (by omega) (by omega)
  · exact block13 j (by omega) (by omega)
  · exact block14 j (by omega) (by omega)
  · exact block15 j (by omega) (by omega)
  · exact block16 j (by omega) (by omega)
  · exact block17 j (by omega) (by omega)
  · exact block18 j (by omega) (by omega)
  · exact block19 j (by omega) (by omega)
  · exact block20 j (by omega) (by omega)
  · exact block21 j (by omega) (by omega)
  · exact block22 j (by omega) (by omega)
  · exact block23 j (by omega) (by omega)
  · exact block24 j (by omega) (by omega)
  · exact block25 j (by omega) (by omega)
  · exact block26 j (by omega) (by omega)
  · exact block27 j (by omega) (by omega)
  · exact block28 j (by omega) (by omega)
  · exact block29 j (by omega) (by omega)
  · exact block30 j (by omega) (by omega)
  · exact block31 j (by omega) (by omega)

def table : Table 19 26 := valid.table

theorem cap : table.Cap 2 := valid.cap

end TreeAudit.T19
