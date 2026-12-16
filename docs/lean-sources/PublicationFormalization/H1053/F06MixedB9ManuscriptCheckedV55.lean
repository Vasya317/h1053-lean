module

public import PublicationFormalization.H1053.F06MixedB9AfterP7S6Checked
import PublicationFormalization.H1053.F06B9U5ArchivedP6S7RanksCheckedR2
import PublicationFormalization.H1053.F06B9U5P3S13ArchiveRankFieldV55
import PublicationFormalization.H1053.F06B9U5P4S11ArchiveRankFieldV55
import PublicationFormalization.H1053.F06B9U5P5S9ArchiveRankFieldV55
import PublicationFormalization.H1053.F06B9U5P5S10ArchiveRankFieldV55
import PublicationFormalization.H1053.F06B9U5P6S8ArchiveRankFieldV55
import PublicationFormalization.H1053.F06B9U5P6S9ArchiveRankFieldV55
import PublicationFormalization.H1053.H1053ArchiveB9u5Case169SharedArchiveRankStreamV55Bounds
import PublicationFormalization.H1053.H1053ArchiveB9u5Case170SharedArchiveRankStreamV55Bounds
import PublicationFormalization.H1053.H1053ArchiveB9u5Case171SharedArchiveRankStreamV55Bounds
import PublicationFormalization.H1053.H1053ArchiveB9u5Case172SharedArchiveRankStreamV55Bounds
import PublicationFormalization.H1053.H1053ArchiveB9u5Case174SharedArchiveRankR2
import PublicationFormalization.H1053.H1053ArchiveB9u5Case175SharedArchiveRankR2
import PublicationFormalization.H1053.H1053ArchiveB9u5Case180SharedArchiveRankStreamV55Bounds
import PublicationFormalization.H1053.H1053ArchiveB9u5Case181SharedArchiveRankStreamV55Bounds
import PublicationFormalization.H1053.H1053ArchiveB9u5Case182SharedArchiveRankStreamV55Bounds

namespace PublicationFormalization.H1053

open F05B9U5Archive

universe k t

/-- The exact fixed-base mixed theorem, with all finite archive ranks discharged. -/
public theorem h1053MixedB9_manuscript : MixedB9Statement.{k,t} := by
  apply mixedB9Statement_of_ranksAfterP7S6
  intro K _ _
  exact {
    p3s13 := f06B9U5P3S13ArchiveRanks_checked K,
    p4s11 := f06B9U5P4S11ArchiveRanks_checked K,
    p5s9 := f06B9U5P5S9ArchiveRanks_checked K,
    p5s10 := f06B9U5P5S10ArchiveRanks_checked K,
    p6s8 := f06B9U5P6S8ArchiveRanks_checked K,
    p6s9 := f06B9U5P6S9ArchiveRanks_checked K,
    p6s7 := F05B9U5ArchivedCoverP6S7.remainingArchiveRanks_checked K,
    case169 := B9u5Case169Shared.archiveRank K,
    case170 := B9u5Case170Shared.archiveRank K,
    case171 := B9u5Case171Shared.archiveRank K,
    case172 := B9u5Case172Shared.archiveRank K,
    case174 := B9u5Case174Shared.archiveRank K,
    case175 := B9u5Case175Shared.archiveRank K,
    case180 := B9u5Case180Shared.archiveRank K,
    case181 := B9u5Case181Shared.archiveRank K,
    case182 := B9u5Case182Shared.archiveRank K }

#print axioms h1053MixedB9_manuscript

end PublicationFormalization.H1053
