# Assumption record for Papers.Akerlof1970

This is a model adaptation. Source pages motivate the economic assumptions. The local results are derived in the accompanying article. See its assumption tables for the field definitions. Theorem signatures are in [statements.txt](../../statements.txt).

| Source or basis | Lean declaration | Conditions | Interpretation |
|---|---|---|---|
| Akerlof 1970 pp. 489-491 | `Papers.Akerlof1970.Market` | Ordered finite types | Positive masses and weakly increasing reserves and values |
| Model convention | `Papers.Akerlof1970.total` | Function and prefix | Mass-weighted sum over positive indices |
| Model convention | `Papers.Akerlof1970.mass` | Prefix | Cumulative weight without normalization |
| Akerlof 1970 pp. 489-491 | `Papers.Akerlof1970.price` | Positive prefix in economic use | Competitive mean of buyer values |
| Derived here | `Papers.Akerlof1970.massPos` | Positive prefix | Denominator is strictly positive |
| Derived here | `Papers.Akerlof1970.cash` | Positive prefix | Revenue equals price times mass |
| Derived here | `Papers.Akerlof1970.priceCap` | Positive prefix | Last value bounds the mean |
| Derived here | `Papers.Akerlof1970.priceMono` | Positive j at most k | Mean increases weakly with inclusion |
| Akerlof 1970 pp. 489-491 | `Papers.Akerlof1970.Accept` | Current i and target j | Zero always allowed, otherwise positive i and weak price test |
| Model convention | `Papers.Akerlof1970.viable` | Prefix i | Top seller accepts the prefix price, or i is zero |
| Model convention | `Papers.Akerlof1970.step` | Current prefix | Largest affordable index at most n |
| Model convention | `Papers.Akerlof1970.best` | Whole market | Largest viable prefix at most n |
| Derived here | `Papers.Akerlof1970.stepBound` | Any input | Supply cannot exceed population |
| Derived here | `Papers.Akerlof1970.threshold` | Target j at most n | Membership equals the acceptance test |
| Derived here | `Papers.Akerlof1970.stepMono` | Ordered inputs | Repricing preserves their order |
| Derived here | `Papers.Akerlof1970.fixedTest` | Prefix i at most n | Viability and rejection of next seller if present |
| Derived here | `Papers.Akerlof1970.bestSpec` | Whole market | Feasibility, viability and maximality |
| Derived here | `Papers.Akerlof1970.greatestFixed` | Whole market | Largest viable prefix is greatest fixed point |
| Derived here | `Papers.Akerlof1970.collapse` | Whole market | Every nonempty prefix fails strictly |
| Derived here | `Papers.Akerlof1970.full` | Positive n | Last seller accepts full mean |
| Derived here | `Papers.Akerlof1970.partialTrade` | Positive n | Some prefix viable and full prefix fails |
| Model convention | `Papers.Akerlof1970.orbit` | Round t | Start from all sellers and reprice |
| Derived here | `Papers.Akerlof1970.bracket` | Any t | Iterates remain between best and n |
| Derived here | `Papers.Akerlof1970.drop` | Best below i at most n | Strict decline above the greatest fixed point |
| Derived here | `Papers.Akerlof1970.stays` | At best at t, k at least t | Persistence through round k |
| Derived here | `Papers.Akerlof1970.timeBound` | Any t | Already stable or at least t deletions |
| Derived here | `Papers.Akerlof1970.ends` | Whole market | Population less survivors suffices |
| Model convention | `Papers.Akerlof1970.depth` | Whole market | First time at the selected prefix |
| Derived here | `Papers.Akerlof1970.deadline` | Any t | Time bound exactly when best reached |
| Derived here | `Papers.Akerlof1970.depthBound` | Whole market | Depth bounded by excluded count |
| Model convention | `Papers.Akerlof1970.Path` | Length t and endpoint j | Decreasing affordability edges above best |
| Derived here | `Papers.Akerlof1970.pathTest` | Any t and j | Reachable endpoints fill the remaining interval |
| Derived here | `Papers.Akerlof1970.exactDepth` | Any t | A path with t edges exists exactly before depth |
| Derived here | `Papers.Akerlof1970.oneAtATime` | Unit drops above best to n | Attainment of the excluded-count bound |
| Model convention | `Papers.Akerlof1970.staircase` | Any natural size | Unit weights and a linear value schedule |
| Derived here | `Papers.Akerlof1970.stairPrice` | Positive prefix | Mean equals index less one half |
| Derived here | `Papers.Akerlof1970.sharpDepth` | Any natural size | Total collapse in exactly n rounds |
| Model convention | `Papers.Akerlof1970.surplus` | Prefix k | Realized value less reservation cost |
| Model convention | `Papers.Akerlof1970.firstBest` | Whole market | Observe quality and discard negative gains |
| Model convention | `Papers.Akerlof1970.loss` | Selected trade | Benchmark less realized gains |
| Model convention | `Papers.Akerlof1970.negative` | Whole market | Absolute sum of negative trade gains |
| Model convention | `Papers.Akerlof1970.spread` | Prefix k | Reserve dispersion below the top reserve |
| Model convention | `Papers.Akerlof1970.buffer` | Prefix k | Revenue net of uniform top reserve |
| Derived here | `Papers.Akerlof1970.bufferTest` | Positive prefix | Buffer sign characterizes viability |
| Derived here | `Papers.Akerlof1970.spreadPos` | Any prefix | Reserve dispersion is nonnegative |
| Derived here | `Papers.Akerlof1970.survivorBuffer` | Selected prefix | Viability implies weakly positive buffer |
| Derived here | `Papers.Akerlof1970.decomposition` | Whole market | Full surplus plus negative part gives benchmark |
| Derived here | `Papers.Akerlof1970.bounds` | Whole market | Loss lies between zero and first best |
| Derived here | `Papers.Akerlof1970.lossIdentity` | Whole market | Exact gap from the dispersion bound |
| Derived here | `Papers.Akerlof1970.strictBound` | Best strictly below n | Full deficit gives strict inequality |
| Derived here | `Papers.Akerlof1970.collapseLoss` | Best equals zero | All attainable gains are lost |
| Model convention | `Papers.Akerlof1970.pair` | Real d below two | Two types with unit weights |
| Derived here | `Papers.Akerlof1970.sharpLoss` | Real d between zero and two | One survivor and slack exactly d |
