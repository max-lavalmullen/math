import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111000111 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.vertex 3145725951) (.splitE (.vertex 2608855039) (.vertex 2340419583))) .sym))
theorem AllVertexPart_r111000111 : eq4AllCover ⟨⟨175921860444160,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111000111 _ (by decide +kernel)
#print axioms AllVertexPart_r111000111
private def cert_AllVertexPart_r1110010000 : BernAllVtxCert := (.splitQ (.vertex 1425275903) (.splitZ (.splitE (.splitP (.splitQ (.vertex 1459092479) (.vertex 385348607)) (.vertex 1425275903)) (.vertex 1458830335)) (.splitE (.vertex 351534079) (.vertex 1425275903))))
theorem AllVertexPart_r1110010000 : eq4AllCover ⟨⟨140737488355328,175921860444160⟩,⟨211106232532992,246290604621824⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110010000 _ (by decide +kernel)
#print axioms AllVertexPart_r1110010000
end FourBernoulliIntervals
