import TreeAudit.BatchPeak289
import TreeAudit.BatchPeak306
import TreeAudit.BatchPeak323
import TreeAudit.BatchPeak340
import TreeAudit.BatchPeak357
import TreeAudit.BatchPeak374
import TreeAudit.BatchPeak391
import TreeAudit.BatchPeak408
import TreeAudit.BatchPeak425
import TreeAudit.BatchPeak442
import TreeAudit.BatchPeak459
import TreeAudit.BatchPeak476
import TreeAudit.BatchPeak493

namespace TreeAudit
def batchDepths : List ℕ :=
  [289, 293, 296, 300, 303, 306, 310, 313, 317, 320, 323, 327, 330, 334, 337, 340, 344, 347, 350, 354, 357, 361, 364, 367, 371, 374, 378, 381, 384, 388, 391, 395, 398, 401, 405, 408, 412, 415, 418, 422, 425, 429, 432, 435, 439, 442, 446, 449, 452, 456, 459, 462, 466, 469, 473, 476, 479, 483, 486, 490, 493, 496]

theorem batch_ok {d : ℕ} (h : d ∈ batchDepths) :
    ∃ r, Batch.Recipe.ready r d = true := by
  simp only [batchDepths,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Batch.ready289
  · exact Batch.ready293
  · exact Batch.ready296
  · exact Batch.ready300
  · exact Batch.ready303
  · exact Batch.ready306
  · exact Batch.ready310
  · exact Batch.ready313
  · exact Batch.ready317
  · exact Batch.ready320
  · exact Batch.ready323
  · exact Batch.ready327
  · exact Batch.ready330
  · exact Batch.ready334
  · exact Batch.ready337
  · exact Batch.ready340
  · exact Batch.ready344
  · exact Batch.ready347
  · exact Batch.ready350
  · exact Batch.ready354
  · exact Batch.ready357
  · exact Batch.ready361
  · exact Batch.ready364
  · exact Batch.ready367
  · exact Batch.ready371
  · exact Batch.ready374
  · exact Batch.ready378
  · exact Batch.ready381
  · exact Batch.ready384
  · exact Batch.ready388
  · exact Batch.ready391
  · exact Batch.ready395
  · exact Batch.ready398
  · exact Batch.ready401
  · exact Batch.ready405
  · exact Batch.ready408
  · exact Batch.ready412
  · exact Batch.ready415
  · exact Batch.ready418
  · exact Batch.ready422
  · exact Batch.ready425
  · exact Batch.ready429
  · exact Batch.ready432
  · exact Batch.ready435
  · exact Batch.ready439
  · exact Batch.ready442
  · exact Batch.ready446
  · exact Batch.ready449
  · exact Batch.ready452
  · exact Batch.ready456
  · exact Batch.ready459
  · exact Batch.ready462
  · exact Batch.ready466
  · exact Batch.ready469
  · exact Batch.ready473
  · exact Batch.ready476
  · exact Batch.ready479
  · exact Batch.ready483
  · exact Batch.ready486
  · exact Batch.ready490
  · exact Batch.ready493
  · exact Batch.ready496

end TreeAudit
